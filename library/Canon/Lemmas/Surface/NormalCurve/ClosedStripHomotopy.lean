/-
Closed curves cut into pieces in the closed triangles of a triangulation given on the closed
surface: the straight homotopy, triangle by triangle.
-/
import Canon.Lemmas.Surface.PuncturedTriangulation
import Canon.Lemmas.Surface.NormalCurve.PieceGlue
import Canon.Lemmas.Surface.NormalCurve.Reparam
import Canon.Lemmas.Surface.NormalCurveCores

/-!
# The straight homotopy in the closed triangles

Let `T` be a triangulation of a closed surface by closed triangles, the corners going to the
punctures.  A closed curve of the surface is *cut into pieces* when the line is cut by a
periodic sequence of times and, between two consecutive times, the curve is the image of a
continuous path of one closed triangle.  The pieces may pass through the corners, and a piece
may have length zero: such curves live in the closed surface, not in the complement of the
punctures.

Two closed curves cut into pieces in the same triangles are freely homotopic as soon as, at
every cut time, the straight segment between the ends of the two pieces before it and the
straight segment between the starts of the two pieces after it have the same image.  This holds
when the four points lie on two sides which are glued, and correspond under the gluing.

The pieces are indexed by the integers, periodically.  To build such curves, the same notion is
given on one period, with finitely many pieces indexed by natural numbers; the two are related
by the periodic extension of the data of one period.

## Main definitions

* `Surface.PuncturedIdealTriangulation.IsPiecewiseLift T γ m t f y`: the closed curve `γ` is cut
  at the times `t` into pieces which are the images of the paths `y j` of the triangles `f j`.
* `Surface.PuncturedIdealTriangulation.IsWindowLift T γ m w f y`: the same on one period, cut
  at the times `w 0 ≤ … ≤ w m = w 0 + 1`.
* `Surface.IsSideFlip k l x z`: the point `x` of the side `k` of a triangle and the point `z` of
  the side `l` of a triangle correspond under the affine bijection which exchanges the ends.

## Main statements

* `Surface.exists_continuous_of_monotone_strips`: gluing of maps which are continuous on the
  closed strips cut out by a weakly increasing periodic sequence.
* `Surface.PuncturedIdealTriangulation.exists_isPiecewiseLift`: the closed curve with given
  pieces.
* `Surface.PuncturedIdealTriangulation.IsPiecewiseLift.loopHomotopic`: the straight homotopy.
* `Surface.PuncturedIdealTriangulation.exists_isWindowLift`,
  `Surface.PuncturedIdealTriangulation.IsWindowLift.loopHomotopic`: the closed curve with given
  pieces and the straight homotopy, on one period.
* `Surface.PuncturedIdealTriangulation.faceMap_eq_of_isSideFlip`: corresponding points of two
  glued sides have the same image.
* `Surface.IdealTriangulation.IsCutStructure.isPiecewiseLift`: a cut structure of a curve of
  the punctured surface cuts the curve into pieces in the closed triangles.
* `Surface.IdealTriangulation.IsCutStructure.exists_loopHomotopic_const`: a cut closed curve
  which turns around one vertex is null-homotopic in the closed surface.
-/

open Set

noncomputable section

namespace Surface

/-! ### Strips which may have length zero -/

section Strips

variable {m : ℕ} {t t' : ℤ → ℝ}

/-- Every real number lies in one of the half open intervals `[t j, t (j + 1))` cut out by a
weakly increasing sequence `t` which increases by `1` every `m` steps. -/
theorem exists_le_lt_of_monotone (ht : Monotone t) (hadd : ∀ j, t (j + m) = t j + 1) (s : ℝ) :
    ∃ j : ℤ, t j ≤ s ∧ s < t (j + 1) := by
  have hne : ∃ j : ℤ, t j ≤ s := by
    refine ⟨0 + ⌊s - t 0⌋ * m, ?_⟩
    rw [add_mul_of_add hadd]
    have := Int.floor_le (s - t 0)
    linarith
  have hbdd : ∃ B : ℤ, ∀ j : ℤ, t j ≤ s → j ≤ B := by
    refine ⟨0 + (⌊s - t 0⌋ + 1) * m, fun j hj => ?_⟩
    by_contra hlt
    have h1 := ht (not_le.1 hlt).le
    rw [add_mul_of_add hadd] at h1
    have := Int.lt_floor_add_one (s - t 0)
    push_cast at h1
    linarith
  obtain ⟨j, hj, hmax⟩ := Int.exists_greatest_of_bdd hbdd hne
  refine ⟨j, hj, ?_⟩
  by_contra hle
  have := hmax (j + 1) (not_lt.1 hle)
  omega

/-- **Gluing along strips which may have length zero.**  Let `t` be a weakly increasing
sequence of real numbers which increases by `1` every `m` steps.  Maps `G j` which are
continuous on the closed strips `U × [t j, t (j + 1)]` and agree on the common lines
`U × {t (j + 1)}` of consecutive strips are the restrictions of one continuous map. -/
theorem exists_continuous_of_monotone_strips {U X : Type*} [TopologicalSpace U]
    [TopologicalSpace X] (ht : Monotone t) (hadd : ∀ j, t (j + m) = t j + 1)
    (G : ℤ → U × ℝ → X) (hG : ∀ j, ContinuousOn (G j) (univ ×ˢ Icc (t j) (t (j + 1))))
    (hglue : ∀ j u, G j (u, t (j + 1)) = G (j + 1) (u, t (j + 1))) :
    ∃ H : U × ℝ → X, Continuous H ∧ ∀ j u, ∀ s ∈ Icc (t j) (t (j + 1)), H (u, s) = G j (u, s) := by
  choose idx hidx using exists_le_lt_of_monotone ht hadd
  have hlt : ∀ {i j : ℤ}, t i < t j → i < j := fun {i j} h => by
    by_contra hcon
    exact absurd (ht (not_lt.1 hcon)) (not_le.2 h)
  have hstep : ∀ (j : ℤ) (u : U) (n : ℕ), t (j + n) ≤ t (j + 1) →
      G (j + n) (u, t (j + 1)) = G j (u, t (j + 1)) := by
    intro j u n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have e : j + ((n + 1 : ℕ) : ℤ) = j + n + 1 := by push_cast; ring
      rw [e] at hn ⊢
      have h1 : t (j + n) ≤ t (j + 1) := (ht (by omega)).trans hn
      have h2 : t (j + n + 1) = t (j + 1) := le_antisymm hn (ht (by omega))
      have h3 := hglue (j + n) u
      rw [h2] at h3
      rw [← h3, ih h1]
  have hval : ∀ j u, ∀ s ∈ Icc (t j) (t (j + 1)), G (idx s) (u, s) = G j (u, s) := by
    intro j u s hs
    have h1 : j < idx s + 1 := hlt (hs.1.trans_lt (hidx s).2)
    rcases hs.2.lt_or_eq with h2 | h2
    · have h3 : idx s < j + 1 := hlt ((hidx s).1.trans_lt h2)
      rw [show idx s = j by omega]
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, idx s = j + n := ⟨(idx s - j).toNat, by omega⟩
      have h3 : t (j + n) ≤ t (j + 1) := by
        rw [← hn, ← h2]
        exact (hidx s).1
      rw [hn, h2]
      exact hstep j u n h3
  refine ⟨fun p => G (idx p.2) p, ?_, hval⟩
  have hcov : ⋃ j : ℤ, (univ : Set U) ×ˢ Icc (t j) (t (j + 1)) = univ :=
    eq_univ_of_forall fun p =>
      mem_iUnion.2 ⟨idx p.2, mem_univ _, (hidx p.2).1, (hidx p.2).2.le⟩
  have hlf : LocallyFinite fun j : ℤ => (univ : Set U) ×ˢ Icc (t j) (t (j + 1)) := by
    intro p
    refine ⟨univ ×ˢ Ioo (p.2 - 1) (p.2 + 1), prod_mem_nhds Filter.univ_mem
      (Ioo_mem_nhds (by linarith) (by linarith)), ?_⟩
    refine (finite_Icc (idx (p.2 - 1)) (idx (p.2 + 1))).subset fun j hj => ?_
    obtain ⟨⟨u, s⟩, ⟨-, hs⟩, ⟨-, hs'⟩⟩ := hj
    simp only at hs hs'
    have h1 : j < idx (p.2 + 1) + 1 := hlt (hs.1.trans_lt (hs'.2.trans (hidx (p.2 + 1)).2))
    have h2 : idx (p.2 - 1) < j + 1 :=
      hlt (((hidx (p.2 - 1)).1.trans_lt hs'.1).trans_le hs.2)
    exact ⟨by omega, by omega⟩
  refine hlf.continuous hcov (fun j => isClosed_univ.prod isClosed_Icc) fun j => ?_
  refine (hG j).congr fun p hp => ?_
  obtain ⟨u, s⟩ := p
  exact hval j u s hp.2

/-- **Matching a periodic sequence of times with one which may repeat its terms.**  For a
strictly increasing sequence `t` and a weakly increasing sequence `t'` of real numbers which
both increase by `1` every `m` steps there is a continuous map `φ` of the line with
`φ (t j) = t' j` which sends every interval `[t j, t (j + 1)]` into `[t' j, t' (j + 1)]` and
commutes with the translation by `1`. -/
theorem exists_reparam_of_monotone (hm : 0 < m) (ht : StrictMono t) (ht' : Monotone t')
    (hadd : ∀ j, t (j + m) = t j + 1) (hadd' : ∀ j, t' (j + m) = t' j + 1) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ (∀ j, φ (t j) = t' j) ∧
      (∀ j, ∀ s ∈ Icc (t j) (t (j + 1)), φ s ∈ Icc (t' j) (t' (j + 1))) ∧
      ∀ s, φ (s + 1) = φ s + 1 := by
  have hpos : ∀ j, 0 < t (j + 1) - t j := fun j => sub_pos.2 (ht (by omega))
  have hpos' : ∀ j, 0 ≤ t' (j + 1) - t' j := fun j => sub_nonneg.2 (ht' (by omega))
  obtain ⟨H, hH, hHG⟩ := exists_continuous_of_strips (U := Unit) hm ht hadd
    (fun j p => t' j + (p.2 - t j) / (t (j + 1) - t j) * (t' (j + 1) - t' j))
    (fun j => Continuous.continuousOn (by fun_prop))
    (fun j u => by
      simp only
      rw [div_self (hpos j).ne', sub_self, zero_div]
      ring)
  have hval : ∀ j, ∀ s ∈ Icc (t j) (t (j + 1)),
      H ((), s) = t' j + (s - t j) / (t (j + 1) - t j) * (t' (j + 1) - t' j) :=
    fun j s hs => hHG j () s hs
  refine ⟨fun s => H ((), s), hH.comp (by fun_prop), fun j => ?_, fun j s hs => ?_, fun s => ?_⟩
  · simp only
    rw [hval j (t j) ⟨le_rfl, (ht (by omega)).le⟩, sub_self, zero_div, zero_mul, add_zero]
  · simp only
    rw [hval j s hs]
    have h0 : 0 ≤ (s - t j) / (t (j + 1) - t j) := div_nonneg (sub_nonneg.2 hs.1) (hpos j).le
    have h1 : (s - t j) / (t (j + 1) - t j) ≤ 1 :=
      (div_le_one (hpos j)).2 (sub_le_sub_right hs.2 _)
    have h2 := mul_nonneg h0 (hpos' j)
    have h3 := mul_nonneg (sub_nonneg.2 h1) (hpos' j)
    constructor
    · linarith
    · nlinarith
  · obtain ⟨j, hj, -⟩ := existsUnique_mem_Ico_of_add hm ht hadd s
    have e1 : t (j + m) = t j + 1 := hadd j
    have e2 : t (j + m + 1) = t (j + 1) + 1 := by
      rw [show j + (m : ℤ) + 1 = j + 1 + m by ring, hadd]
    have e1' : t' (j + m) = t' j + 1 := hadd' j
    have e2' : t' (j + m + 1) = t' (j + 1) + 1 := by
      rw [show j + (m : ℤ) + 1 = j + 1 + m by ring, hadd']
    have hs1 : s + 1 ∈ Icc (t (j + m)) (t (j + m + 1)) := by
      rw [e1, e2]
      exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    simp only
    rw [hval (j + m) (s + 1) hs1, hval j s ⟨hj.1, hj.2.le⟩, e1, e2, e1', e2']
    have e3 : s + 1 - (t j + 1) = s - t j := by ring
    have e4 : t (j + 1) + 1 - (t j + 1) = t (j + 1) - t j := by ring
    have e5 : t' (j + 1) + 1 - (t' j + 1) = t' (j + 1) - t' j := by ring
    rw [e3, e4, e5]
    ring

end Strips

/-! ### Corresponding points of two sides -/

/-- The point `x` of the side `k` of a closed triangle and the point `z` of the side `l` of a
closed triangle *correspond*: they are exchanged by the affine bijection of the two sides which
sends the corner `k` to the corner `l + 1` and the corner `k + 1` to the corner `l`.  The side
`k` is the set of the points whose barycentric coordinate `k + 2` vanishes. -/
def IsSideFlip (k l : Fin 3) (x z : Fin 3 → ℝ) : Prop :=
  x (k + 2) = 0 ∧ z (l + 2) = 0 ∧ z l = x (k + 1) ∧ z (l + 1) = x k

/-- Correspondence of the points of two sides is symmetric. -/
theorem IsSideFlip.symm {k l : Fin 3} {x z : Fin 3 → ℝ} (h : IsSideFlip k l x z) :
    IsSideFlip l k z x :=
  ⟨h.2.1, h.1, h.2.2.2.symm, h.2.2.1.symm⟩

/-- Combinations with the same weights of corresponding points correspond: the bijection of the
two sides is affine. -/
theorem IsSideFlip.combo {k l : Fin 3} {x x' z z' : Fin 3 → ℝ} (h : IsSideFlip k l x z)
    (h' : IsSideFlip k l x' z') (c : ℝ) :
    IsSideFlip k l ((1 - c) • x + c • x') ((1 - c) • z + c • z') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [*]

/-- The corner at which the side `k` ends corresponds to the corner at which the side `l`
starts. -/
theorem isSideFlip_single_succ (k l : Fin 3) :
    IsSideFlip k l (Pi.single (k + 1) 1) (Pi.single l 1) := by
  fin_cases k <;> fin_cases l <;> simp [IsSideFlip]

/-- The corner at which the side `k` starts corresponds to the corner at which the side `l`
ends. -/
theorem isSideFlip_single (k l : Fin 3) :
    IsSideFlip k l (Pi.single k 1) (Pi.single (l + 1) 1) :=
  (isSideFlip_single_succ l k).symm

/-- At a cut time of a cut structure, the end of a piece and the start of the next one are
corresponding points of the two sides of the cut structure. -/
theorem IdealTriangulation.IsCutStructure.isSideFlip_succ {S : Type*} [TopologicalSpace S]
    {F E : Type*} {lam : IdealTriangulation S F E} {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F}
    {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ} (h : lam.IsCutStructure γ m t f a b y) (j : ℤ) :
    IsSideFlip (b j) (a (j + 1)) (y j (t (j + 1))) (y (j + 1) (t (j + 1))) :=
  ⟨h.stop j, h.start (j + 1), (h.sideGlued_succ j).1, (h.sideGlued_succ j).2⟩

namespace PuncturedIdealTriangulation

variable {S : Type*} [TopologicalSpace S] {V : Set S} {F E : Type*}
  {T : PuncturedIdealTriangulation S V F E} {γ γ' : ℝ → S} {m : ℕ} {t t' : ℤ → ℝ} {f : ℤ → F}
  {y y' : ℤ → ℝ → Fin 3 → ℝ}

/-- **Glued sides.**  Corresponding points of two different sides with the same label have the
same image in the surface. -/
theorem faceMap_eq_of_isSideFlip (T : PuncturedIdealTriangulation S V F E) {g g' : F}
    {k l : Fin 3} (hne : (g, k) ≠ (g', l)) (hside : T.side g k = T.side g' l)
    {x z : Fin 3 → ℝ} (hflip : IsSideFlip k l x z) (hx : x ∈ stdSimplex ℝ (Fin 3))
    (hz : z ∈ stdSimplex ℝ (Fin 3)) : T.faceMap g ⟨x, hx⟩ = T.faceMap g' ⟨z, hz⟩ :=
  congrArg T.toHomeomorph (ClosedRealization.mk_eq_mk_of_glued
    ⟨k, l, hne, hside, hflip.1, hflip.2.1, hflip.2.2.1, hflip.2.2.2⟩)

/-- The corner at which a side ends and the corner at which the side glued to it starts are the
same point of the surface. -/
theorem faceMap_triangleCorner_eq_of_side (T : PuncturedIdealTriangulation S V F E) {g g' : F}
    {k l : Fin 3} (hne : (g, k) ≠ (g', l)) (hside : T.side g k = T.side g' l) :
    T.faceMap g (triangleCorner (k + 1)) = T.faceMap g' (triangleCorner l) :=
  T.faceMap_eq_of_isSideFlip hne hside (isSideFlip_single_succ k l) _ _

/-! ### Closed curves cut into pieces in the closed triangles -/

/-- The closed curve `γ` of the surface is *cut into pieces in the closed triangles* of `T`:
the times `t j`, `j : ℤ`, increase weakly, `m` of them in each period, and between `t j` and
`t (j + 1)` the curve is the image, under the characteristic map of the closed triangle `f j`,
of the continuous path `y j` of that triangle, given in barycentric coordinates; everything is
periodic.  A piece may have length zero, and the paths may pass through the corners. -/
structure IsPiecewiseLift (T : PuncturedIdealTriangulation S V F E) (γ : ℝ → S) (m : ℕ)
    (t : ℤ → ℝ) (f : ℤ → F) (y : ℤ → ℝ → Fin 3 → ℝ) : Prop where
  pos : 0 < m
  monotone : Monotone t
  t_add : ∀ j, t (j + m) = t j + 1
  f_add : ∀ j, f (j + m) = f j
  y_add : ∀ j s, y (j + m) (s + 1) = y j s
  continuousOn : ∀ j, ContinuousOn (y j) (Icc (t j) (t (j + 1)))
  lift : ∀ j, ∀ s ∈ Icc (t j) (t (j + 1)),
    ∃ h : y j s ∈ stdSimplex ℝ (Fin 3), T.faceMap (f j) ⟨y j s, h⟩ = γ s

open Classical in
/-- The characteristic map of the closed triangle `g` on the points of the plane of barycentric
coordinates: the value `x₀` outside the triangle. -/
def faceMapD (T : PuncturedIdealTriangulation S V F E) (x₀ : S) (g : F) (x : Fin 3 → ℝ) : S :=
  if h : x ∈ stdSimplex ℝ (Fin 3) then T.faceMap g ⟨x, h⟩ else x₀

/-- On the closed triangle, `faceMapD` is the characteristic map. -/
theorem faceMapD_eq (T : PuncturedIdealTriangulation S V F E) (x₀ : S) (g : F)
    {x : Fin 3 → ℝ} (h : x ∈ stdSimplex ℝ (Fin 3)) : T.faceMapD x₀ g x = T.faceMap g ⟨x, h⟩ :=
  dif_pos h

/-- The image under a characteristic map of a continuous family of points of the closed
triangle is continuous. -/
theorem continuousOn_faceMapD (T : PuncturedIdealTriangulation S V F E) (x₀ : S) (g : F)
    {X : Type*} [TopologicalSpace X] {s : Set X} {p : X → Fin 3 → ℝ} (hp : ContinuousOn p s)
    (hmem : ∀ x ∈ s, p x ∈ stdSimplex ℝ (Fin 3)) :
    ContinuousOn (fun x => T.faceMapD x₀ g (p x)) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hr : Continuous fun x : s => T.faceMap g ⟨p x.1, hmem x.1 x.2⟩ :=
    (T.continuous_faceMap g).comp ((continuousOn_iff_continuous_domRestrict.1 hp).subtype_mk _)
  exact hr.congr fun x => (T.faceMapD_eq x₀ g (hmem x.1 x.2)).symm

namespace IsPiecewiseLift

/-- The paths of the pieces stay in the closed triangle. -/
theorem mem (h : T.IsPiecewiseLift γ m t f y) {j : ℤ} {s : ℝ}
    (hs : s ∈ Icc (t j) (t (j + 1))) : y j s ∈ stdSimplex ℝ (Fin 3) :=
  (h.lift j s hs).1

/-- On the interval of a piece, the curve is the image of the path of the piece. -/
theorem eq_faceMapD (h : T.IsPiecewiseLift γ m t f y) (x₀ : S) {j : ℤ} {s : ℝ}
    (hs : s ∈ Icc (t j) (t (j + 1))) : γ s = T.faceMapD x₀ (f j) (y j s) := by
  obtain ⟨h1, h2⟩ := h.lift j s hs
  rw [T.faceMapD_eq x₀ (f j) h1, h2]

/-- Every time lies in the interval of a piece. -/
theorem exists_mem_Icc (h : T.IsPiecewiseLift γ m t f y) (s : ℝ) :
    ∃ j, s ∈ Icc (t j) (t (j + 1)) := by
  obtain ⟨j, h1, h2⟩ := exists_le_lt_of_monotone h.monotone h.t_add s
  exact ⟨j, h1, h2.le⟩

/-- A curve cut into pieces in the closed triangles has period `1`. -/
theorem periodic (h : T.IsPiecewiseLift γ m t f y) : Function.Periodic γ 1 := by
  intro s
  obtain ⟨j, hj⟩ := h.exists_mem_Icc s
  have hj' : s + 1 ∈ Icc (t (j + m)) (t (j + m + 1)) := by
    rw [h.t_add j, show j + (m : ℤ) + 1 = j + 1 + m by ring, h.t_add (j + 1)]
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  rw [h.eq_faceMapD (γ 0) hj', h.eq_faceMapD (γ 0) hj, h.y_add, h.f_add]

/-- A curve cut into pieces in the closed triangles is continuous. -/
theorem continuous (h : T.IsPiecewiseLift γ m t f y) : Continuous γ := by
  obtain ⟨H, hH, hHG⟩ := exists_continuous_of_monotone_strips (U := Unit) h.monotone
    h.t_add (fun j p => T.faceMapD (γ 0) (f j) (y j p.2))
    (fun j => T.continuousOn_faceMapD (γ 0) (f j)
      ((h.continuousOn j).comp continuous_snd.continuousOn fun p hp => hp.2)
      fun p hp => h.mem hp.2)
    (fun j u => by
      simp only
      rw [← h.eq_faceMapD (γ 0) ⟨h.monotone (by omega), le_rfl⟩,
        ← h.eq_faceMapD (γ 0) ⟨le_rfl, h.monotone (by omega)⟩])
  have e : γ = fun s => H ((), s) := funext fun s => by
    obtain ⟨j, hj⟩ := h.exists_mem_Icc s
    rw [hHG j () s hj]
    exact h.eq_faceMapD (γ 0) hj
  rw [e]
  exact hH.comp (by fun_prop)

end IsPiecewiseLift

/-- **The closed curve with given pieces.**  Periodic paths of the closed triangles, over the
intervals cut out by a periodic sequence of times, such that the end of every path and the
start of the next one have the same image in the surface, are the pieces of a closed curve. -/
theorem exists_isPiecewiseLift (T : PuncturedIdealTriangulation S V F E) (hm : 0 < m)
    (ht : Monotone t) (hadd : ∀ j, t (j + m) = t j + 1) (hf : ∀ j, f (j + m) = f j)
    (hy : ∀ j s, y (j + m) (s + 1) = y j s)
    (hc : ∀ j, ContinuousOn (y j) (Icc (t j) (t (j + 1))))
    (hmem : ∀ j, ∀ s ∈ Icc (t j) (t (j + 1)), y j s ∈ stdSimplex ℝ (Fin 3))
    (hglue : ∀ j (h1 : y j (t (j + 1)) ∈ stdSimplex ℝ (Fin 3))
      (h2 : y (j + 1) (t (j + 1)) ∈ stdSimplex ℝ (Fin 3)),
      T.faceMap (f j) ⟨_, h1⟩ = T.faceMap (f (j + 1)) ⟨_, h2⟩) :
    ∃ γ : ℝ → S, T.IsPiecewiseLift γ m t f y := by
  have h0 : y 0 (t 0) ∈ stdSimplex ℝ (Fin 3) := hmem 0 (t 0) ⟨le_rfl, ht (by omega)⟩
  obtain ⟨H, hH, hHG⟩ := exists_continuous_of_monotone_strips (U := Unit) ht hadd
    (fun j p => T.faceMapD (T.faceMap (f 0) ⟨_, h0⟩) (f j) (y j p.2))
    (fun j => T.continuousOn_faceMapD _ (f j)
      ((hc j).comp continuous_snd.continuousOn fun p hp => hp.2) fun p hp => hmem j p.2 hp.2)
    (fun j u => by
      have h1 := hmem j (t (j + 1)) ⟨ht (by omega), le_rfl⟩
      have h2 := hmem (j + 1) (t (j + 1)) ⟨le_rfl, ht (by omega)⟩
      simp only
      rw [T.faceMapD_eq _ (f j) h1, T.faceMapD_eq _ (f (j + 1)) h2]
      exact hglue j h1 h2)
  refine ⟨fun s => H ((), s), hm, ht, hadd, hf, hy, hc, fun j s hs => ⟨hmem j s hs, ?_⟩⟩
  rw [hHG j () s hs]
  exact (T.faceMapD_eq _ (f j) (hmem j s hs)).symm

/-- **The straight homotopy in the closed triangles.**  Two closed curves cut into pieces in the
same closed triangles (the cut times and the paths may differ) are freely homotopic in the
surface as soon as, at every cut time, the straight segment between the ends of the two pieces
before it and the straight segment between the starts of the two pieces after it have the same
image, point by point. -/
theorem IsPiecewiseLift.loopHomotopic (h : T.IsPiecewiseLift γ m t f y)
    (h' : T.IsPiecewiseLift γ' m t' f y')
    (hglue : ∀ j (c : ℝ), 0 ≤ c → c ≤ 1 →
      ∀ (h1 : (1 - c) • y j (t (j + 1)) + c • y' j (t' (j + 1)) ∈ stdSimplex ℝ (Fin 3))
        (h2 : (1 - c) • y (j + 1) (t (j + 1)) + c • y' (j + 1) (t' (j + 1)) ∈
          stdSimplex ℝ (Fin 3)),
        T.faceMap (f j) ⟨_, h1⟩ = T.faceMap (f (j + 1)) ⟨_, h2⟩) :
    LoopHomotopic γ γ' := by
  obtain ⟨τ, hτ, hτadd⟩ : ∃ τ : ℤ → ℝ, StrictMono τ ∧ ∀ j, τ (j + m) = τ j + 1 := by
    have hm : (0 : ℝ) < m := by exact_mod_cast h.pos
    refine ⟨fun j => (j : ℝ) / m, fun i j hij => ?_, fun j => ?_⟩
    · exact div_lt_div_of_pos_right (by exact_mod_cast hij) hm
    · push_cast
      field_simp
  obtain ⟨ψ, hψ, hψt, hψI, hψ1⟩ :=
    exists_reparam_of_monotone h.pos hτ h.monotone hτadd h.t_add
  obtain ⟨ψ', hψ', hψt', hψI', hψ1'⟩ :=
    exists_reparam_of_monotone h.pos hτ h'.monotone hτadd h'.t_add
  have hc0 : ∀ u : ℝ, 0 ≤ max 0 (min 1 u) := fun u => le_max_left _ _
  have hc1 : ∀ u : ℝ, max 0 (min 1 u) ≤ 1 := fun u => max_le zero_le_one (min_le_left _ _)
  have hmem : ∀ j (p : ℝ × ℝ), p.2 ∈ Icc (τ j) (τ (j + 1)) →
      (1 - max 0 (min 1 p.1)) • y j (ψ p.2) + max 0 (min 1 p.1) • y' j (ψ' p.2) ∈
        stdSimplex ℝ (Fin 3) := fun j p hp =>
    convex_stdSimplex ℝ (Fin 3) (h.mem (hψI j p.2 hp)) (h'.mem (hψI' j p.2 hp))
      (sub_nonneg.2 (hc1 p.1)) (hc0 p.1) (by ring)
  have hclamp : Continuous fun p : ℝ × ℝ => max 0 (min 1 p.1) :=
    continuous_const.max (continuous_const.min continuous_fst)
  obtain ⟨H, hH, hHG⟩ := exists_continuous_of_strips (U := ℝ) h.pos hτ hτadd
    (fun j p => T.faceMapD (γ 0) (f j)
      ((1 - max 0 (min 1 p.1)) • y j (ψ p.2) + max 0 (min 1 p.1) • y' j (ψ' p.2)))
    (fun j => T.continuousOn_faceMapD (γ 0) (f j)
      (((continuous_const.sub hclamp).continuousOn.smul
        ((h.continuousOn j).comp (hψ.comp continuous_snd).continuousOn
          fun p hp => hψI j p.2 hp.2)).add
        (hclamp.continuousOn.smul ((h'.continuousOn j).comp
          (hψ'.comp continuous_snd).continuousOn fun p hp => hψI' j p.2 hp.2)))
      fun p hp => hmem j p hp.2)
    (fun j u => by
      have h1 := hmem j (u, τ (j + 1)) ⟨hτ.monotone (by omega), le_rfl⟩
      have h2 := hmem (j + 1) (u, τ (j + 1)) ⟨le_rfl, hτ.monotone (by omega)⟩
      simp only [hψt, hψt'] at h1 h2 ⊢
      rw [T.faceMapD_eq _ _ h1, T.faceMapD_eq _ _ h2]
      exact hglue j _ (hc0 u) (hc1 u) h1 h2)
  have hIcc : ∀ s : ℝ, ∃ j, s ∈ Icc (τ j) (τ (j + 1)) := fun s => by
    obtain ⟨j, hj, -⟩ := existsUnique_mem_Ico_of_add h.pos hτ hτadd s
    exact ⟨j, hj.1, hj.2.le⟩
  have hmid : LoopHomotopic (fun s => γ (ψ s)) fun s => γ' (ψ' s) := by
    refine ⟨H, hH, fun s => ?_, fun s => ?_, fun u s => ?_⟩
    · obtain ⟨j, hj⟩ := hIcc s
      change H (0, s) = γ (ψ s)
      rw [hHG j 0 s hj, h.eq_faceMapD (γ 0) (hψI j s hj)]
      simp
    · obtain ⟨j, hj⟩ := hIcc s
      change H (1, s) = γ' (ψ' s)
      rw [hHG j 1 s hj, h'.eq_faceMapD (γ 0) (hψI' j s hj)]
      simp
    · obtain ⟨j, hj⟩ := hIcc s
      have hj' : s + 1 ∈ Icc (τ (j + m)) (τ (j + m + 1)) := by
        rw [hτadd j, show j + (m : ℤ) + 1 = j + 1 + m by ring, hτadd (j + 1)]
        exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
      rw [hHG (j + m) u (s + 1) hj', hHG j u s hj, hψ1, hψ1', h.y_add, h'.y_add, h.f_add]
  exact ((LoopHomotopic.comp_reparam h.continuous h.periodic hψ hψ1).symm.trans hmid).trans
    (LoopHomotopic.comp_reparam h'.continuous h'.periodic hψ' hψ1')

/-- The straight homotopy for two closed curves cut into pieces in the same closed triangles
whose junction points lie, at every cut time, on two glued sides and correspond under the
gluing. -/
theorem IsPiecewiseLift.loopHomotopic_of_isSideFlip (h : T.IsPiecewiseLift γ m t f y)
    (h' : T.IsPiecewiseLift γ' m t' f y')
    (hglue : ∀ j, ∃ k l, (f j, k) ≠ (f (j + 1), l) ∧ T.side (f j) k = T.side (f (j + 1)) l ∧
      IsSideFlip k l (y j (t (j + 1))) (y (j + 1) (t (j + 1))) ∧
      IsSideFlip k l (y' j (t' (j + 1))) (y' (j + 1) (t' (j + 1)))) :
    LoopHomotopic γ γ' :=
  h.loopHomotopic h' fun j c _ _ h1 h2 => by
    obtain ⟨k, l, hne, hside, hf, hf'⟩ := hglue j
    exact T.faceMap_eq_of_isSideFlip hne hside (hf.combo hf' c) h1 h2

end PuncturedIdealTriangulation

/-! ### Curves given on one period -/

section Window

variable {m : ℕ} {w : ℕ → ℝ} {y : ℕ → ℝ → Fin 3 → ℝ}

/-- The index, among the `m` pieces of one period, of the piece `j`. -/
def windowIndex (m : ℕ) (j : ℤ) : ℕ := (j % (m : ℤ)).toNat

/-- The number of the period which contains the piece `j`. -/
def windowTurn (m : ℕ) (j : ℤ) : ℤ := j / (m : ℤ)

/-- The index and the period of a piece, from a division with remainder. -/
theorem windowIndex_eq (hm : 0 < m) {j q : ℤ} {r : ℕ} (hr : r < m) (hj : (r : ℤ) + m * q = j) :
    windowIndex m j = r ∧ windowTurn m j = q := by
  have h := (Int.ediv_emod_unique (a := j) (b := m) (r := r) (q := q) (by exact_mod_cast hm)).2
    ⟨hj, by positivity, by exact_mod_cast hr⟩
  refine ⟨?_, h.1⟩
  rw [windowIndex, h.2, Int.toNat_natCast]

/-- The index of a piece is less than the number of pieces of a period. -/
theorem windowIndex_lt (hm : 0 < m) (j : ℤ) : windowIndex m j < m := by
  have h1 : j % (m : ℤ) < m := Int.emod_lt_of_pos j (by exact_mod_cast hm)
  have h0 : 0 ≤ j % (m : ℤ) := Int.emod_nonneg j (by exact_mod_cast hm.ne')
  rw [windowIndex]
  omega

/-- A piece is given by its index and its period. -/
theorem windowIndex_add_mul (hm : 0 < m) (j : ℤ) :
    (windowIndex m j : ℤ) + m * windowTurn m j = j := by
  have h0 : 0 ≤ j % (m : ℤ) := Int.emod_nonneg j (by exact_mod_cast hm.ne')
  rw [windowIndex, windowTurn, Int.toNat_of_nonneg h0]
  exact Int.emod_add_mul_ediv j m

/-- The next piece has the next index in the same period, or it is the first piece of the next
period. -/
theorem windowIndex_succ (hm : 0 < m) (j : ℤ) :
    (windowIndex m j + 1 < m ∧ windowIndex m (j + 1) = windowIndex m j + 1 ∧
        windowTurn m (j + 1) = windowTurn m j) ∨
      (windowIndex m j + 1 = m ∧ windowIndex m (j + 1) = 0 ∧
        windowTurn m (j + 1) = windowTurn m j + 1) := by
  have h2 := windowIndex_add_mul hm j
  rcases Nat.lt_or_ge (windowIndex m j + 1) m with h3 | h3
  · refine Or.inl ⟨h3, windowIndex_eq hm h3 ?_⟩
    push_cast
    linarith
  · have h4 : windowIndex m j + 1 = m := by
      have := windowIndex_lt hm j
      omega
    refine Or.inr ⟨h4, windowIndex_eq hm hm ?_⟩
    have h5 : (m : ℤ) = windowIndex m j + 1 := by exact_mod_cast h4.symm
    rw [mul_add, mul_one]
    push_cast
    linarith

/-- The piece `m` steps later has the same index, in the next period. -/
theorem windowIndex_add (hm : 0 < m) (j : ℤ) :
    windowIndex m (j + m) = windowIndex m j ∧ windowTurn m (j + m) = windowTurn m j + 1 :=
  windowIndex_eq hm (windowIndex_lt hm j) (by
    have := windowIndex_add_mul hm j
    rw [mul_add, mul_one]
    linarith)

/-- The pieces of the first period. -/
theorem windowIndex_natCast {i : ℕ} (hi : i < m) :
    windowIndex m i = i ∧ windowTurn m i = 0 :=
  windowIndex_eq (Nat.zero_lt_of_lt hi) hi (by simp)

/-- The periodic sequence of times which extends the times `w 0, …, w m` of one period. -/
def windowTime (m : ℕ) (w : ℕ → ℝ) (j : ℤ) : ℝ := w (windowIndex m j) + windowTurn m j

/-- The periodic sequence which extends the terms of index less than `m` of a sequence. -/
def windowFace {F : Type*} (m : ℕ) (f : ℕ → F) (j : ℤ) : F := f (windowIndex m j)

/-- The periodic sequence of paths which extends the paths of one period. -/
def windowPath (m : ℕ) (y : ℕ → ℝ → Fin 3 → ℝ) (j : ℤ) (s : ℝ) : Fin 3 → ℝ :=
  y (windowIndex m j) (s - windowTurn m j)

/-- The time after the time `j` of the extended sequence. -/
theorem windowTime_succ (hm : 0 < m) (hwm : w m = w 0 + 1) (j : ℤ) :
    windowTime m w (j + 1) = w (windowIndex m j + 1) + windowTurn m j := by
  rcases windowIndex_succ hm j with ⟨-, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [windowTime, h2, h3]
  · rw [windowTime, h2, h3, h1, hwm]
    push_cast
    ring

/-- The extended sequence of times increases by `1` every `m` steps. -/
theorem windowTime_add (hm : 0 < m) (w : ℕ → ℝ) (j : ℤ) :
    windowTime m w (j + m) = windowTime m w j + 1 := by
  obtain ⟨h1, h2⟩ := windowIndex_add hm j
  rw [windowTime, h1, h2, windowTime]
  push_cast
  ring

/-- The extended sequence of times increases weakly. -/
theorem monotone_windowTime (hm : 0 < m) (hle : ∀ i < m, w i ≤ w (i + 1))
    (hwm : w m = w 0 + 1) : Monotone (windowTime m w) :=
  monotone_int_of_le_succ fun j => by
    rw [windowTime_succ hm hwm, windowTime]
    linarith [hle _ (windowIndex_lt hm j)]

/-- The extended sequence of faces is periodic. -/
theorem windowFace_add {F : Type*} (hm : 0 < m) (f : ℕ → F) (j : ℤ) :
    windowFace m f (j + m) = windowFace m f j := by
  rw [windowFace, (windowIndex_add hm j).1, windowFace]

/-- The face after the face `j` of the extended sequence. -/
theorem windowFace_succ {F : Type*} (hm : 0 < m) {f : ℕ → F} (hfm : f m = f 0) (j : ℤ) :
    windowFace m f (j + 1) = f (windowIndex m j + 1) := by
  rcases windowIndex_succ hm j with ⟨-, h2, -⟩ | ⟨h1, h2, -⟩
  · rw [windowFace, h2]
  · rw [windowFace, h2, h1, hfm]

/-- The extended sequence of paths is periodic. -/
theorem windowPath_add (hm : 0 < m) (y : ℕ → ℝ → Fin 3 → ℝ) (j : ℤ) (s : ℝ) :
    windowPath m y (j + m) (s + 1) = windowPath m y j s := by
  obtain ⟨h1, h2⟩ := windowIndex_add hm j
  rw [windowPath, h1, h2, windowPath]
  congr 1
  push_cast
  ring

/-- The end of the path `j` of the extended sequence. -/
theorem windowPath_succ_left (hm : 0 < m) (hwm : w m = w 0 + 1) (y : ℕ → ℝ → Fin 3 → ℝ)
    (j : ℤ) : windowPath m y j (windowTime m w (j + 1)) =
      y (windowIndex m j) (w (windowIndex m j + 1)) := by
  rw [windowTime_succ hm hwm, windowPath, add_sub_cancel_right]

/-- The start of the path after the path `j` of the extended sequence. -/
theorem windowPath_succ_right (hm : 0 < m) (hwm : w m = w 0 + 1)
    (hym : y m (w m) = y 0 (w 0)) (j : ℤ) : windowPath m y (j + 1) (windowTime m w (j + 1)) =
      y (windowIndex m j + 1) (w (windowIndex m j + 1)) := by
  rw [windowTime_succ hm hwm]
  rcases windowIndex_succ hm j with ⟨-, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [windowPath, h2, h3, add_sub_cancel_right]
  · rw [windowPath, h2, h3, h1, hym, hwm]
    congr 1
    push_cast
    ring

/-- A time of the interval of the piece `j` of the extended sequence, moved back to the first
period, lies in the interval of the piece of the same index. -/
theorem sub_windowTurn_mem (hm : 0 < m) (hwm : w m = w 0 + 1) {j : ℤ} {s : ℝ}
    (hs : s ∈ Icc (windowTime m w j) (windowTime m w (j + 1))) :
    s - windowTurn m j ∈ Icc (w (windowIndex m j)) (w (windowIndex m j + 1)) := by
  rw [windowTime_succ hm hwm, windowTime] at hs
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- The paths of the extended sequence are continuous on their intervals. -/
theorem continuousOn_windowPath (hm : 0 < m) (hwm : w m = w 0 + 1)
    (hc : ∀ i < m, ContinuousOn (y i) (Icc (w i) (w (i + 1)))) (j : ℤ) :
    ContinuousOn (windowPath m y j) (Icc (windowTime m w j) (windowTime m w (j + 1))) :=
  (hc _ (windowIndex_lt hm j)).comp
    (by fun_prop : Continuous fun s : ℝ => s - windowTurn m j).continuousOn
    fun _ hs => sub_windowTurn_mem hm hwm hs

end Window

namespace PuncturedIdealTriangulation

variable {S : Type*} [TopologicalSpace S] {V : Set S} {F E : Type*}
  {T : PuncturedIdealTriangulation S V F E} {γ γ' : ℝ → S} {m : ℕ} {w w' : ℕ → ℝ}
  {f : ℕ → F} {y y' : ℕ → ℝ → Fin 3 → ℝ}

/-- The characteristic maps at equal points of equal triangles. -/
theorem faceMap_congr (T : PuncturedIdealTriangulation S V F E) {g g' : F} {x x' : Fin 3 → ℝ}
    (eg : g = g') (ex : x = x') (hx : x ∈ stdSimplex ℝ (Fin 3))
    (hx' : x' ∈ stdSimplex ℝ (Fin 3)) : T.faceMap g ⟨x, hx⟩ = T.faceMap g' ⟨x', hx'⟩ := by
  subst eg ex
  rfl

/-- The closed curve `γ` of period `1` is *cut into pieces in the closed triangles on one
period*: the times `w 0 ≤ w 1 ≤ … ≤ w m = w 0 + 1` cut one period into `m` intervals, and on
the interval from `w i` to `w (i + 1)` the curve is the image, under the characteristic map of
the closed triangle `f i`, of the continuous path `y i`.  The terms of index `m` stand for the
first piece of the next period: `f m = f 0`, and the path `y m` starts at the time `w m` where
the path `y 0` starts at the time `w 0`. -/
structure IsWindowLift (T : PuncturedIdealTriangulation S V F E) (γ : ℝ → S) (m : ℕ)
    (w : ℕ → ℝ) (f : ℕ → F) (y : ℕ → ℝ → Fin 3 → ℝ) : Prop where
  pos : 0 < m
  periodic : Function.Periodic γ 1
  le_succ : ∀ i < m, w i ≤ w (i + 1)
  w_m : w m = w 0 + 1
  f_m : f m = f 0
  y_m : y m (w m) = y 0 (w 0)
  continuousOn : ∀ i < m, ContinuousOn (y i) (Icc (w i) (w (i + 1)))
  lift : ∀ i < m, ∀ s ∈ Icc (w i) (w (i + 1)),
    ∃ h : y i s ∈ stdSimplex ℝ (Fin 3), T.faceMap (f i) ⟨y i s, h⟩ = γ s

/-- A closed curve cut into pieces on one period is cut into pieces, by the periodic
extension of the times, the faces and the paths. -/
theorem IsWindowLift.isPiecewiseLift (h : T.IsWindowLift γ m w f y) :
    T.IsPiecewiseLift γ m (windowTime m w) (windowFace m f) (windowPath m y) where
  pos := h.pos
  monotone := monotone_windowTime h.pos h.le_succ h.w_m
  t_add := windowTime_add h.pos w
  f_add := windowFace_add h.pos f
  y_add := windowPath_add h.pos y
  continuousOn := continuousOn_windowPath h.pos h.w_m h.continuousOn
  lift j s hs := by
    obtain ⟨h1, h2⟩ := h.lift _ (windowIndex_lt h.pos j) _ (sub_windowTurn_mem h.pos h.w_m hs)
    refine ⟨h1, h2.trans ?_⟩
    have h3 := h.periodic.sub_int_mul_eq (x := s) (windowTurn m j)
    rwa [mul_one] at h3

/-- A closed curve cut into pieces is cut into pieces on one period, by the pieces
`0, …, m - 1`. -/
theorem IsPiecewiseLift.isWindowLift {t : ℤ → ℝ} {f : ℤ → F} {y : ℤ → ℝ → Fin 3 → ℝ}
    (h : T.IsPiecewiseLift γ m t f y) :
    T.IsWindowLift γ m (fun i => t i) (fun i => f i) fun i => y i where
  pos := h.pos
  periodic := h.periodic
  le_succ i _ := h.monotone (by push_cast; omega)
  w_m := by simpa using h.t_add 0
  f_m := by simpa using h.f_add 0
  y_m := by
    have h1 := h.y_add 0 (t 0)
    have h2 := h.t_add 0
    rw [zero_add] at h1 h2
    simpa [h2] using h1
  continuousOn i _ := by
    have h1 := h.continuousOn i
    push_cast
    exact h1
  lift i _ s hs := by
    push_cast at hs
    exact h.lift i s hs

/-- The end of a piece and the start of the next one have the same image. -/
theorem IsWindowLift.faceMap_succ (h : T.IsWindowLift γ m w f y) {i : ℕ} (hi : i < m)
    (h1 : y i (w (i + 1)) ∈ stdSimplex ℝ (Fin 3))
    (h2 : y (i + 1) (w (i + 1)) ∈ stdSimplex ℝ (Fin 3)) :
    T.faceMap (f i) ⟨_, h1⟩ = T.faceMap (f (i + 1)) ⟨_, h2⟩ := by
  obtain ⟨h0, e1⟩ := h.lift i hi (w (i + 1)) ⟨h.le_succ i hi, le_rfl⟩
  rw [e1]
  rcases Nat.lt_or_ge (i + 1) m with h3 | h3
  · obtain ⟨_, e2⟩ := h.lift (i + 1) h3 (w (i + 1)) ⟨le_rfl, h.le_succ (i + 1) h3⟩
    exact e2.symm
  · obtain rfl : i + 1 = m := by omega
    obtain ⟨h4, e2⟩ := h.lift 0 h.pos (w 0) ⟨le_rfl, h.le_succ 0 h.pos⟩
    rw [(T.faceMap_congr h.f_m h.y_m h2 h4).trans e2, h.w_m, h.periodic]

/-- **The closed curve with given pieces on one period.**  Paths of the closed triangles over
the intervals cut out of one period by the times `w 0 ≤ … ≤ w m = w 0 + 1`, such that the end of
every path and the start of the next one have the same image in the surface (the path after
the last one being the first one, a period later), are the pieces of a closed curve. -/
theorem exists_isWindowLift (T : PuncturedIdealTriangulation S V F E) (hm : 0 < m)
    (hle : ∀ i < m, w i ≤ w (i + 1)) (hwm : w m = w 0 + 1) (hfm : f m = f 0)
    (hym : y m (w m) = y 0 (w 0)) (hc : ∀ i < m, ContinuousOn (y i) (Icc (w i) (w (i + 1))))
    (hmem : ∀ i < m, ∀ s ∈ Icc (w i) (w (i + 1)), y i s ∈ stdSimplex ℝ (Fin 3))
    (hglue : ∀ i < m, ∀ (h1 : y i (w (i + 1)) ∈ stdSimplex ℝ (Fin 3))
      (h2 : y (i + 1) (w (i + 1)) ∈ stdSimplex ℝ (Fin 3)),
      T.faceMap (f i) ⟨_, h1⟩ = T.faceMap (f (i + 1)) ⟨_, h2⟩) :
    ∃ γ : ℝ → S, T.IsWindowLift γ m w f y := by
  have hg : ∀ j (h1 : windowPath m y j (windowTime m w (j + 1)) ∈ stdSimplex ℝ (Fin 3))
      (h2 : windowPath m y (j + 1) (windowTime m w (j + 1)) ∈ stdSimplex ℝ (Fin 3)),
      T.faceMap (windowFace m f j) ⟨_, h1⟩ = T.faceMap (windowFace m f (j + 1)) ⟨_, h2⟩ := by
    intro j h1 h2
    have e1 := windowPath_succ_left hm hwm y j
    have e2 := windowPath_succ_right hm hwm hym j
    exact (T.faceMap_congr rfl e1 h1 (e1 ▸ h1)).trans
      ((hglue _ (windowIndex_lt hm j) (e1 ▸ h1) (e2 ▸ h2)).trans
        (T.faceMap_congr (windowFace_succ hm hfm j) e2 h2 (e2 ▸ h2)).symm)
  obtain ⟨γ, hγ⟩ := T.exists_isPiecewiseLift hm (monotone_windowTime hm hle hwm)
    (windowTime_add hm w) (windowFace_add hm f) (windowPath_add hm y)
    (continuousOn_windowPath hm hwm hc)
    (fun j s hs => hmem _ (windowIndex_lt hm j) _ (sub_windowTurn_mem hm hwm hs)) hg
  refine ⟨γ, hm, hγ.periodic, hle, hwm, hfm, hym, hc, fun i hi s hs => ?_⟩
  obtain ⟨h1, h2⟩ := windowIndex_natCast hi
  have hs' : s ∈ Icc (windowTime m w i) (windowTime m w (i + 1)) := by
    rw [windowTime_succ hm hwm, windowTime, h1, h2]
    simpa using hs
  obtain ⟨h3, h4⟩ := hγ.lift i s hs'
  refine ⟨hmem i hi s hs, (T.faceMap_congr ?_ ?_ _ h3).trans h4⟩
  · rw [windowFace, h1]
  · rw [windowPath, h1, h2]
    simp

/-- **The straight homotopy, on one period.**  Two closed curves cut into pieces on one period
in the same closed triangles are freely homotopic in the surface as soon as, at the end of
every piece, the straight segment between the ends of the two pieces and the straight segment
between the starts of the two next pieces have the same image, point by point. -/
theorem IsWindowLift.loopHomotopic {f' : ℕ → F} (h : T.IsWindowLift γ m w f y)
    (h' : T.IsWindowLift γ' m w' f' y') (hf : ∀ i ≤ m, f' i = f i)
    (hglue : ∀ i < m, ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      ∀ (h1 : (1 - c) • y i (w (i + 1)) + c • y' i (w' (i + 1)) ∈ stdSimplex ℝ (Fin 3))
        (h2 : (1 - c) • y (i + 1) (w (i + 1)) + c • y' (i + 1) (w' (i + 1)) ∈
          stdSimplex ℝ (Fin 3)),
        T.faceMap (f i) ⟨_, h1⟩ = T.faceMap (f (i + 1)) ⟨_, h2⟩) :
    LoopHomotopic γ γ' := by
  have hp' : T.IsPiecewiseLift γ' m (windowTime m w') (windowFace m f) (windowPath m y') := by
    have e : windowFace m f' = windowFace m f :=
      funext fun j => hf _ (windowIndex_lt h.pos j).le
    rw [← e]
    exact h'.isPiecewiseLift
  refine h.isPiecewiseLift.loopHomotopic hp' fun j c hc0 hc1 h1 h2 => ?_
  have e1 : (1 - c) • windowPath m y j (windowTime m w (j + 1)) +
      c • windowPath m y' j (windowTime m w' (j + 1)) =
      (1 - c) • y (windowIndex m j) (w (windowIndex m j + 1)) +
        c • y' (windowIndex m j) (w' (windowIndex m j + 1)) := by
    rw [windowPath_succ_left h.pos h.w_m, windowPath_succ_left h.pos h'.w_m]
  have e2 : (1 - c) • windowPath m y (j + 1) (windowTime m w (j + 1)) +
      c • windowPath m y' (j + 1) (windowTime m w' (j + 1)) =
      (1 - c) • y (windowIndex m j + 1) (w (windowIndex m j + 1)) +
        c • y' (windowIndex m j + 1) (w' (windowIndex m j + 1)) := by
    rw [windowPath_succ_right h.pos h.w_m h.y_m, windowPath_succ_right h.pos h'.w_m h'.y_m]
  exact (T.faceMap_congr rfl e1 h1 (e1 ▸ h1)).trans
    ((hglue _ (windowIndex_lt h.pos j) c hc0 hc1 (e1 ▸ h1) (e2 ▸ h2)).trans
      (T.faceMap_congr (windowFace_succ h.pos h.f_m j) e2 h2 (e2 ▸ h2)).symm)

end PuncturedIdealTriangulation

/-- **From the punctured surface to the closed surface.**  A cut structure of a closed curve
for an ideal triangulation whose characteristic maps are, through a map `ι` into the closed
surface, those of the closed triangles of `T`, cuts the image of the curve into pieces in the
closed triangles, with the same times, faces and paths. -/
theorem IdealTriangulation.IsCutStructure.isPiecewiseLift {S : Type*} [TopologicalSpace S]
    {V : Set S} {F E : Type*} {T : PuncturedIdealTriangulation S V F E} {S' : Type*}
    [TopologicalSpace S'] {lam : IdealTriangulation S' F E} {ι : S' → S}
    (hface : ∀ (g : F) (x : idealTriangle), ι (lam.faceMap g x) = T.faceMap g (toSimplex x))
    {δ : ℝ → S'} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}
    (h : lam.IsCutStructure δ m t f a b y) : T.IsPiecewiseLift (fun s => ι (δ s)) m t f y where
  pos := h.pos
  monotone := h.strictMono.monotone
  t_add := h.t_add
  f_add := h.f_add
  y_add := h.y_add
  continuousOn j := (h.contDiffOn j).continuousOn
  lift j s hs := by
    obtain ⟨h1, h2⟩ := h.lift j s hs
    exact ⟨h1.1, by rw [← h2, hface]; rfl⟩

/-- **A closed curve around a vertex is null-homotopic in the closed surface.**  If every piece
of a cut closed curve of the punctured surface leaves its triangle through the side which
precedes the side through which it came in, so that the curve turns around one vertex, then the
curve is freely homotopic, in the closed surface, to the constant curve at that vertex: every
piece is pulled into the corner between the two sides along straight segments. -/
theorem IdealTriangulation.IsCutStructure.exists_loopHomotopic_const {S : Type*}
    [TopologicalSpace S] {V : Set S} {F E : Type*} {T : PuncturedIdealTriangulation S V F E}
    {S' : Type*} [TopologicalSpace S'] {lam : IdealTriangulation S' F E} {ι : S' → S}
    (hside : lam.side = T.side)
    (hface : ∀ (g : F) (x : idealTriangle), ι (lam.faceMap g x) = T.faceMap g (toSimplex x))
    {δ : ℝ → S'} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}
    (h : lam.IsCutStructure δ m t f a b y) (hab : ∀ j, b j = a j + 2) :
    ∃ x : S, LoopHomotopic (fun s => ι (δ s)) fun _ => x := by
  have hb1 : ∀ j, b j + 1 = a j := fun j => by
    rw [hab, add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, add_zero]
  have hne : ∀ j, (f j, b j) ≠ (f (j + 1), a (j + 1)) := h.side_ne
  have hs : ∀ j, T.side (f j) (b j) = T.side (f (j + 1)) (a (j + 1)) := fun j => by
    rw [← hside]
    exact h.side_eq j
  have hstep : ∀ j, T.faceMap (f (j + 1)) (triangleCorner (a (j + 1))) =
      T.faceMap (f j) (triangleCorner (a j)) := fun j => by
    rw [← T.faceMap_triangleCorner_eq_of_side (hne j) (hs j), hb1]
  have hv : ∀ j,
      T.faceMap (f j) (triangleCorner (a j)) = T.faceMap (f 0) (triangleCorner (a 0)) := by
    intro j
    induction j using Int.induction_on with
    | zero => rfl
    | succ j ih => rw [hstep, ih]
    | pred j ih =>
      rw [← ih, ← hstep (-(j : ℤ) - 1)]
      simp
  refine ⟨T.faceMap (f 0) (triangleCorner (a 0)), ?_⟩
  have h' : T.IsPiecewiseLift (fun _ => T.faceMap (f 0) (triangleCorner (a 0))) m t f
      fun j _ => Pi.single (a j) 1 :=
    { pos := h.pos
      monotone := h.strictMono.monotone
      t_add := h.t_add
      f_add := h.f_add
      y_add := fun j _ => by rw [h.a_add]
      continuousOn := fun j => continuousOn_const
      lift := fun j _ _ => ⟨single_mem_stdSimplex ℝ (a j), hv j⟩ }
  refine (h.isPiecewiseLift hface).loopHomotopic_of_isSideFlip h' fun j =>
    ⟨b j, a (j + 1), hne j, hs j, h.isSideFlip_succ j, ?_⟩
  have h1 := isSideFlip_single_succ (b j) (a (j + 1))
  rwa [hb1] at h1

end Surface
