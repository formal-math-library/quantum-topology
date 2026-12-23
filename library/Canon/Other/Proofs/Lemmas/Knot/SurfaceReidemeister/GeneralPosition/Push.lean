import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Family
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Pushing points of an interval bundle along the surface

In the coordinates of a small disc inside the surface a point may be displaced by a small vector,
cut off outside the disc, and a point of the bundle above it keeps its height. Finitely many such
pushes, composed, move the points over a compact set in all directions of the surface.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.FibreAtlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J 1 M]
  {hM : Module.finrank ℝ E' = 3} {o : ManifoldOrientation J M} {p : M → F}
  (A : FibreAtlas I J hM o p)

/-- The point with given plane coordinates near `b`. -/
def coordPoint (b : F) (y : ℝ × ℝ) : F := (extChartAt I b).symm (A.model.symm y)

/-- The plane coordinates of the interior points of the open set round `b`. -/
def coordImage (b : F) : Set (ℝ × ℝ) :=
  {y | A.model.symm y ∈ interior (extChartAt I b).target ∧ A.coordPoint b y ∈ A.base b}

omit [IsManifold I ∞ F] in
/-- These plane coordinates fill an open set. -/
lemma isOpen_coordImage (b : F) : IsOpen (A.coordImage b) := by
  have h : ContinuousOn (A.coordPoint b) (A.model.symm ⁻¹' interior (extChartAt I b).target) :=
    (continuousOn_extChartAt_symm b).comp A.model.symm.continuous.continuousOn
      fun y hy => interior_subset hy
  exact h.isOpen_inter_preimage (isOpen_interior.preimage A.model.symm.continuous) (A.isOpen_base b)

omit [IsManifold I ∞ F] in
/-- The plane coordinates of the point with given coordinates. -/
lemma surfaceCoord_coordPoint {b : F} {y : ℝ × ℝ} (hy : y ∈ A.coordImage b) :
    surfaceCoord I A.model b (A.coordPoint b y) = y := by
  rw [surfaceCoord, coordPoint, (extChartAt I b).right_inv (interior_subset hy.1)]
  exact A.model.apply_symm_apply y

omit [IsManifold I ∞ F] in
/-- The point with the coordinates of a point of the open set round `b` is that point. -/
lemma coordPoint_surfaceCoord {b x : F} (hx : x ∈ A.base b) :
    A.coordPoint b (surfaceCoord I A.model b x) = x := by
  rw [coordPoint, surfaceCoord, A.model.symm_apply_apply]
  exact (extChartAt I b).left_inv (A.base_subset b hx)

/-- Interior points of the open set round `b` have coordinates in the open image, and the points
with such coordinates are interior. -/
lemma mem_coordImage {b x : F} (hx : x ∈ A.base b) :
    surfaceCoord I A.model b x ∈ A.coordImage b ↔ I.IsInteriorPoint x := by
  have hs : x ∈ (chartAt H b).source := extChartAt_source I b ▸ A.base_subset b hx
  rw [I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H b) hs]
  refine ⟨fun h => ?_, fun h => ⟨?_, (A.coordPoint_surfaceCoord hx).symm ▸ hx⟩⟩
  · have h' := h.1
    rwa [surfaceCoord, A.model.symm_apply_apply] at h'
  · rwa [surfaceCoord, A.model.symm_apply_apply]

/-- Points with coordinates in the open image are interior. -/
lemma isInteriorPoint_coordPoint {b : F} {y : ℝ × ℝ} (hy : y ∈ A.coordImage b) :
    I.IsInteriorPoint (A.coordPoint b y) :=
  (A.mem_coordImage hy.2).1 ((A.surfaceCoord_coordPoint hy).symm ▸ hy)

/-- The point with given coordinates depends smoothly on them. -/
lemma contMDiffOn_coordPoint (b : F) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (A.coordPoint b) (A.coordImage b) :=
  (contMDiffOn_extChartAt_symm b).comp A.model.symm.contDiff.contMDiff.contMDiffOn
    fun _ hy => (interior_subset hy.1 :)

/-- The plane coordinates near `b` are smooth on the open set round `b`. -/
lemma contMDiffOn_surfaceCoord (b : F) :
    ContMDiffOn I 𝓘(ℝ, ℝ × ℝ) ∞ (surfaceCoord I A.model b) (A.base b) :=
  A.model.contDiff.contMDiff.comp_contMDiffOn
    ((contMDiffOn_extChartAt (n := ∞)).mono fun _ hx => extChartAt_source I b ▸ A.base_subset b hx)

/-- The change from the coordinates near `b` to those near `c`. -/
def transition (b c : F) (y : ℝ × ℝ) : ℝ × ℝ := surfaceCoord I A.model c (A.coordPoint b y)

/-- The coordinates near `b` of the interior points common to the open sets round `b` and `c`. -/
def overlap (b c : F) : Set (ℝ × ℝ) := A.coordImage b ∩ A.coordPoint b ⁻¹' A.base c

/-- The common points fill an open set in the coordinates. -/
lemma isOpen_overlap (b c : F) : IsOpen (A.overlap b c) :=
  (A.contMDiffOn_coordPoint b).continuousOn.isOpen_inter_preimage (A.isOpen_coordImage b)
    (A.isOpen_base c)

/-- Changes of coordinates are smooth. -/
lemma contDiffOn_transition (b c : F) : ContDiffOn ℝ ∞ (A.transition b c) (A.overlap b c) :=
  contMDiffOn_iff_contDiffOn.1 ((A.contMDiffOn_surfaceCoord c).comp
    ((A.contMDiffOn_coordPoint b).mono inter_subset_left) fun _ hy => hy.2)

/-- A disc in the coordinates of an open set of the atlas, inside the surface. -/
structure Disc where
  /-- The point whose coordinates are used. -/
  base : F
  /-- The centre in the coordinates. -/
  centre : ℝ × ℝ
  /-- The radius. -/
  radius : ℝ
  radius_pos : 0 < radius
  closedBall_subset : Metric.closedBall centre (3 * radius) ⊆ A.coordImage base

variable {A}

/-- The points of the surface in the disc. -/
def Disc.inner (W : A.Disc) : Set F :=
  A.base W.base ∩ surfaceCoord I A.model W.base ⁻¹' Metric.ball W.centre W.radius

/-- The points of the surface in the disc of three times the radius, where a push may act. -/
def Disc.outer (W : A.Disc) : Set F :=
  A.base W.base ∩ surfaceCoord I A.model W.base ⁻¹' Metric.ball W.centre (3 * W.radius)

/-- The disc is open. -/
lemma Disc.isOpen_inner (W : A.Disc) : IsOpen W.inner :=
  (A.contMDiffOn_surfaceCoord W.base).continuousOn.isOpen_inter_preimage (A.isOpen_base _)
    Metric.isOpen_ball

/-- The larger disc is open. -/
lemma Disc.isOpen_outer (W : A.Disc) : IsOpen W.outer :=
  (A.contMDiffOn_surfaceCoord W.base).continuousOn.isOpen_inter_preimage (A.isOpen_base _)
    Metric.isOpen_ball

/-- Every interior point lies in a disc. -/
lemma exists_disc (A : FibreAtlas I J hM o p) {x : F} (hx : I.IsInteriorPoint x) :
    ∃ W : A.Disc, x ∈ W.inner := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    ((A.isOpen_coordImage x).mem_nhds ((A.mem_coordImage (A.mem_base x)).2 hx))
  exact ⟨⟨x, surfaceCoord I A.model x x, ε / 4, by linarith,
    (Metric.closedBall_subset_ball (by linarith)).trans hball⟩, A.mem_base x,
    Metric.mem_ball_self (by linarith)⟩

/-- The cut-off of a push. -/
def Disc.bump (W : A.Disc) : ContDiffBump W.centre :=
  ⟨W.radius, 2 * W.radius, W.radius_pos, by linarith [W.radius_pos]⟩

/-- The displacement of a push, a bounded function of the parameter. -/
def Disc.displacement (W : A.Disc) (w : ℝ × ℝ) : ℝ × ℝ :=
  (W.radius / 2) • (Real.arctan w.1, Real.arctan w.2)

omit [IsManifold I ∞ F] in
/-- Displacements are smaller than the radius. -/
lemma Disc.norm_displacement_lt (W : A.Disc) (w : ℝ × ℝ) : ‖W.displacement w‖ < W.radius := by
  have h : ∀ x : ℝ, |Real.arctan x| < 2 := fun x => by
    rw [abs_lt]
    constructor <;> linarith [Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x,
      Real.pi_le_four]
  rw [Disc.displacement, norm_smul, Real.norm_of_nonneg (by linarith [W.radius_pos]),
    Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [max_lt (h w.1) (h w.2), W.radius_pos]

omit [IsManifold I ∞ F] in
/-- The displacement vanishes at the parameter zero, to first order a multiple of it. -/
lemma Disc.hasFDerivAt_displacement (W : A.Disc) :
    W.displacement 0 = 0 ∧ HasFDerivAt W.displacement
      ((W.radius / 2) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
  refine ⟨by simp [Disc.displacement], ?_⟩
  have h : HasDerivAt Real.arctan 1 0 := by simpa using Real.hasDerivAt_arctan 0
  have h₁ : HasFDerivAt (fun w : ℝ × ℝ => Real.arctan w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := by
    simpa [Function.comp_def] using
      h.comp_hasFDerivAt_of_eq (0 : ℝ × ℝ) hasFDerivAt_fst Prod.fst_zero.symm
  have h₂ : HasFDerivAt (fun w : ℝ × ℝ => Real.arctan w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := by
    simpa [Function.comp_def] using
      h.comp_hasFDerivAt_of_eq (0 : ℝ × ℝ) hasFDerivAt_snd Prod.snd_zero.symm
  exact ((h₁.prodMk h₂).const_smul (W.radius / 2)).congr_fderiv
    (by ext <;> simp)

/-- The coordinates of a displaced point. -/
def Disc.shifted (W : A.Disc) (w y : ℝ × ℝ) : ℝ × ℝ := y + W.bump y • W.displacement w

omit [IsManifold I ∞ F] in
/-- A displaced point of the larger disc stays inside the coordinate image. -/
lemma Disc.shifted_mem (W : A.Disc) (w : ℝ × ℝ) {y : ℝ × ℝ}
    (hy : y ∈ Metric.ball W.centre (3 * W.radius)) : W.shifted w y ∈ A.coordImage W.base := by
  refine W.closedBall_subset ?_
  rw [Metric.mem_closedBall, dist_eq_norm, Disc.shifted]
  rw [Metric.mem_ball, dist_eq_norm] at hy
  rcases lt_or_ge ‖y - W.centre‖ (2 * W.radius) with h | h
  · calc ‖y + W.bump y • W.displacement w - W.centre‖
        = ‖(y - W.centre) + W.bump y • W.displacement w‖ := by congr 1; abel
      _ ≤ ‖y - W.centre‖ + ‖W.displacement w‖ := by
          refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [norm_smul, Real.norm_of_nonneg W.bump.nonneg]
          exact mul_le_of_le_one_left (norm_nonneg _) W.bump.le_one
      _ ≤ 3 * W.radius := by linarith [W.norm_displacement_lt w]
  · rw [W.bump.zero_of_le_dist (by rwa [dist_eq_norm])]
    simpa using hy.le

open Classical in
/-- The push of a disc: over it the point of the surface is displaced and the height kept,
elsewhere nothing moves. -/
def Disc.push (W : A.Disc) (w : ℝ × ℝ) (y : M) : M :=
  if p y ∈ W.outer then
    A.point W.base (A.coordPoint W.base (W.shifted w (surfaceCoord I A.model W.base (p y))))
      (A.height W.base y)
  else y

omit [IsManifold I ∞ F] in
/-- A push with parameter zero moves nothing. -/
lemma Disc.push_zero (W : A.Disc) (y : M) : W.push 0 y = y := by
  unfold Disc.push
  split_ifs with h
  · rw [Disc.shifted, W.hasFDerivAt_displacement.1, smul_zero, add_zero,
      A.coordPoint_surfaceCoord h.1, A.point_height _ _ h.1]
  · rfl

omit [IsManifold I ∞ F] in
/-- Over the disc a push displaces the coordinates. -/
lemma Disc.proj_push (W : A.Disc) (w : ℝ × ℝ) {y : M} (hy : p y ∈ W.inner) :
    p (W.push w y) ∈ A.base W.base ∧ surfaceCoord I A.model W.base (p (W.push w y)) =
      surfaceCoord I A.model W.base (p y) + W.displacement w := by
  have hb := Metric.mem_ball.1 hy.2
  have ho : p y ∈ W.outer := ⟨hy.1, Metric.mem_ball.2 (by linarith [W.radius_pos])⟩
  have hm := W.shifted_mem w ho.2
  rw [Disc.push, if_pos ho, A.proj_point _ _ hm.2 _ (A.height_mem _ _ ho.1),
    A.surfaceCoord_coordPoint hm]
  refine ⟨hm.2, ?_⟩
  rw [Disc.shifted, W.bump.one_of_mem_closedBall hb.le, one_smul]

/-- A push keeps the points over the interior there. -/
lemma Disc.isInteriorPoint_push (W : A.Disc) (w : ℝ × ℝ) {y : M}
    (hy : I.IsInteriorPoint (p y)) : I.IsInteriorPoint (p (W.push w y)) := by
  unfold Disc.push
  split_ifs with h
  · have hm := W.shifted_mem w h.2
    rw [A.proj_point _ _ hm.2 _ (A.height_mem _ _ h.1)]
    exact A.isInteriorPoint_coordPoint hm
  · exact hy

variable [T2Space F]

/-- Pushes are smooth in the parameter and the point together. -/
lemma Disc.contMDiff_push (W : A.Disc) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod J) J ∞ fun z : (ℝ × ℝ) × M => W.push z.1 z.2 := by
  let K : Set F := A.coordPoint W.base '' Metric.closedBall W.centre (2 * W.radius)
  have hKsub : Metric.closedBall W.centre (2 * W.radius) ⊆ A.coordImage W.base :=
    (Metric.closedBall_subset_closedBall (by linarith [W.radius_pos])).trans W.closedBall_subset
  have hK : IsClosed K := (((isCompact_closedBall _ _).image_of_continuousOn
    ((A.contMDiffOn_coordPoint W.base).continuousOn.mono hKsub))).isClosed
  have hp : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod J) I ∞ fun z : (ℝ × ℝ) × M => p z.2 :=
    A.contMDiff_proj.comp contMDiff_snd
  set N : Set ((ℝ × ℝ) × M) := (fun z => p z.2) ⁻¹' W.outer with hNd
  have hN : IsOpen N := W.isOpen_outer.preimage hp.continuous
  set S : Set ((ℝ × ℝ) × M) := (fun z => p z.2) ⁻¹' Kᶜ with hSd
  have hS : IsOpen S := hK.isOpen_compl.preimage hp.continuous
  have hcov : univ ⊆ N ∪ S := fun z _ => by
    by_cases h : p z.2 ∈ K
    · obtain ⟨y, hy, hyz⟩ := h
      refine Or.inl ?_
      show p z.2 ∈ W.outer
      rw [← hyz]
      refine ⟨(hKsub hy).2, ?_⟩
      rw [mem_preimage, A.surfaceCoord_coordPoint (hKsub hy)]
      exact Metric.closedBall_subset_ball (by linarith [W.radius_pos]) hy
    · exact Or.inr h
  have h₁ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod J) J ∞ (fun z : (ℝ × ℝ) × M => W.push z.1 z.2) N := by
    have hψ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod J) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun z : (ℝ × ℝ) × M => surfaceCoord I A.model W.base (p z.2)) N :=
      (A.contMDiffOn_surfaceCoord W.base).comp hp.contMDiffOn fun z hz => hz.1
    have hd : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (ℝ × ℝ) => W.shifted q.1 q.2 :=
      contDiff_snd.add ((W.bump.contDiff.comp contDiff_snd).smul (((Real.contDiff_arctan.comp
        (contDiff_fst.comp contDiff_fst)).prodMk (Real.contDiff_arctan.comp
        (contDiff_snd.comp contDiff_fst))).const_smul (W.radius / 2)))
    have hg := hd.contMDiff.comp_contMDiffOn
      ((contMDiff_fst.contMDiffOn (s := N)).prodMk_space hψ)
    have hh : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod J) 𝓘(ℝ) ∞
        (fun z : (ℝ × ℝ) × M => A.height W.base z.2) N :=
      (A.contMDiffOn_height W.base).comp contMDiff_snd.contMDiffOn fun z hz => hz.1
    refine ((A.contMDiffOn_point W.base).comp (((A.contMDiffOn_coordPoint W.base).comp hg
      fun z hz => W.shifted_mem z.1 hz.2).prodMk hh)
      fun z hz => ⟨(W.shifted_mem z.1 hz.2).2, A.height_mem _ _ hz.1⟩).congr
      fun z hz => if_pos hz
  have h₂ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod J) J ∞ (fun z : (ℝ × ℝ) × M => W.push z.1 z.2) S := by
    refine contMDiff_snd.contMDiffOn.congr fun z hz => ?_
    unfold Disc.push
    split_ifs with h
    · have hout : surfaceCoord I A.model W.base (p z.2) ∉
          Metric.closedBall W.centre (2 * W.radius) := fun hc =>
        hz ⟨_, hc, A.coordPoint_surfaceCoord h.1⟩
      rw [Disc.shifted, W.bump.zero_of_le_dist (by
        rw [Metric.mem_closedBall, not_le] at hout; exact hout.le), zero_smul, add_zero,
        A.coordPoint_surfaceCoord h.1, A.point_height _ _ h.1]
    · rfl
  exact contMDiffOn_univ.1 ((h₁.union_of_isOpen h₂ hN hS).mono hcov)

omit [T2Space F]

/-- Finitely many pushes, one after another. -/
def pushes : ∀ {n : ℕ}, (Fin n → A.Disc) → (Fin n → ℝ × ℝ) → M → M
  | 0, _, _, y => y
  | n + 1, W, v, y => (W (Fin.last n)).push (v (Fin.last n)) (pushes (Fin.init W) (Fin.init v) y)

omit [IsManifold I ∞ F] in
/-- Pushes with all parameters zero move nothing. -/
lemma pushes_zero : ∀ {n : ℕ} (W : Fin n → A.Disc) (y : M), pushes W 0 y = y
  | 0, _, _ => rfl
  | n + 1, W, y => by
    show (W (Fin.last n)).push 0 (pushes (Fin.init W) 0 y) = y
    rw [pushes_zero, Disc.push_zero]

omit [IsManifold I ∞ F] in
/-- When only one parameter is nonzero only that push acts. -/
lemma pushes_single : ∀ {n : ℕ} (W : Fin n → A.Disc) (a : Fin n) (w : ℝ × ℝ) (y : M),
    pushes W (Pi.single a w) y = (W a).push w y
  | 0, _, a, _, _ => a.elim0
  | n + 1, W, a, w, y => by
    show (W (Fin.last n)).push _ (pushes (Fin.init W)
      (Fin.init (Pi.single a w : Fin (n + 1) → ℝ × ℝ)) y) = _
    induction a using Fin.lastCases with
    | last =>
      rw [show Fin.init (Pi.single (Fin.last n) w : Fin (n + 1) → ℝ × ℝ) = 0 from funext fun i => by
        simp [Fin.init, (Fin.castSucc_lt_last i).ne], pushes_zero, Pi.single_eq_same]
    | cast i =>
      rw [show Fin.init (Pi.single i.castSucc w : Fin (n + 1) → ℝ × ℝ) = Pi.single i w from
        funext fun j => by simp [Fin.init, Pi.single_apply],
        pushes_single, Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne', Disc.push_zero]
      rfl

/-- Pushes keep the points over the interior there. -/
lemma isInteriorPoint_pushes : ∀ {n : ℕ} (W : Fin n → A.Disc) (v : Fin n → ℝ × ℝ) {y : M},
    I.IsInteriorPoint (p y) → I.IsInteriorPoint (p (pushes W v y))
  | 0, _, _, _, h => h
  | n + 1, W, _, _, h =>
    (W (Fin.last n)).isInteriorPoint_push _ (isInteriorPoint_pushes (Fin.init W) _ h)

/-- Composed pushes are smooth in the parameters and the point together. -/
lemma contMDiff_pushes [T2Space F] : ∀ {n : ℕ} (W : Fin n → A.Disc),
    ContMDiff (𝓘(ℝ, Fin n → ℝ × ℝ).prod J) J ∞
      fun z : (Fin n → ℝ × ℝ) × M => pushes W z.1 z.2
  | 0, _ => contMDiff_snd
  | n + 1, W => by
    have hl : ContMDiff (𝓘(ℝ, Fin (n + 1) → ℝ × ℝ).prod J) 𝓘(ℝ, ℝ × ℝ) ∞
        fun z : (Fin (n + 1) → ℝ × ℝ) × M => z.1 (Fin.last n) :=
      (contDiff_apply ℝ (ℝ × ℝ) (Fin.last n)).contMDiff.comp contMDiff_fst
    have hi : ContMDiff (𝓘(ℝ, Fin (n + 1) → ℝ × ℝ).prod J) 𝓘(ℝ, Fin n → ℝ × ℝ) ∞
        fun z : (Fin (n + 1) → ℝ × ℝ) × M => Fin.init z.1 :=
      (contDiff_pi.2 fun j : Fin n => contDiff_apply ℝ (ℝ × ℝ) j.castSucc).contMDiff.comp
        contMDiff_fst
    exact (W (Fin.last n)).contMDiff_push.comp
      (hl.prodMk ((contMDiff_pushes (Fin.init W)).comp (hi.prodMk contMDiff_snd)))

end Canon.FibreAtlas
