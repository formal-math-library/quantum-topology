/-
Ribbon diagrams over a surface given by band vectors are shown by diagrams given by normals.
-/
import Canon.Bridge.Proofs.CGP.State.Thickening.Back.Combinatorics
import Canon.Bridge.Proofs.Export.CGP.MarkColouring
import Canon.Bridge.Proofs.Skein.Ribbon.GraphDrawing
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Figure
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Normal
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Reframe
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Ends

/-!
# Diagrams given by band vectors are shown by diagrams given by normals

Let the coupons of a `Canon.SkeinDiagram` climb from bottom base to top base. Normals along its
ribbons, smooth and with directions and band vectors a positive frame, make it a
`RibbonGraphB.SurfaceDiagram` with the same squares and the same colours.

## Main definitions

* `Links5.SurfaceSkein.IsNormalFraming`: normals along the ribbons.
* `Links5.SurfaceSkein.IsNormalFraming.diagram`: the diagram given by normals.

## Main results

* `Links5.SurfaceSkein.IsNormalFraming.isFigureOf`: it has the figure of the diagram.
-/

open CategoryTheory MonoidalCategory Set Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology

universe w v u

noncomputable section

namespace Links5.SurfaceSkein

open Canon (SkeinObject SkeinDiagram CouponColour EmbeddedRibbonGraph)
open RibbonGraphB (SurfaceBoundary SurfaceDiagram IsOrientedAtlas unitSquare spaceDeriv det3 level
  outward IsSurfaceLegAt IsSurfaceVerticalEnd)
open RibbonSkein.OtherBridge (lineObj labelColour labelArrow level_decide portPoint_mem
  unitSquare_eq)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Colouring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] (T : EmbeddedRibbonGraph C (CouponColour C) I N)

/-- The object of a base of the abstract graph of a graph is that of the side of the label. -/
theorem baseColour_openGraph (c : Fin T.numCoupons) (top : Bool) :
    T.openGraph.baseColour (fun ρ => T.strandColour (T.ribbonEquiv.symm ρ)) c top =
      lineObj (bif top then (T.label c).top else (T.label c).bottom) :=
  (Export.MarkTable.baseColour_eq_signed T.openGraph _ c top).trans
    (congrArg lineObj ((T.map_portBases id c top).trans (by simp)))

/-- The abstract graph of a graph, coloured as the graph. -/
def openColouring : T.openGraph.Colouring C where
  ribbon ρ := T.strandColour (T.ribbonEquiv.symm ρ)
  coupon c := eqToHom (baseColour_openGraph T c false) ≫ labelColour (T.label c) ≫
    eqToHom (baseColour_openGraph T c true).symm

end Colouring

variable {M : Type w} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  {X Y : SkeinObject C 𝓘(ℝ, ℝ × ℝ) M}

/-- Curves on the line that continue the strands of a diagram given by band vectors, with normals
along them: direction, band vector and normal form positive frames, and the normals of the vertical
parts near the two faces are those of the points there. -/
structure IsNormalFraming (T : SkeinDiagram X Y) (γ : T.graph.Strand → ℝ → M × ℝ)
    (ν : T.graph.Strand → ℝ → ℝ × ℝ × ℝ) : Prop where
  smooth : ∀ e s, IsSmoothAlong (fun s => (γ e s).1) (ν e) univ s
  height : ∀ e, ContDiff ℝ ∞ fun s => (γ e s).2
  periodic : ∀ i, Periodic (ν (.inl i)) 1
  curve_eq : ∀ e, ∀ s ∈ T.graph.domain e, γ e s = T.graph.curve e s
  det3_pos : ∀ e, ∀ s ∈ T.graph.domain e,
    0 < det3 (triple (T.graph.velocity e s)) (triple (bandVector T e s)) (ν e s)
  vertical : ∀ Z, Z = X ∨ Z = Y → ∀ j e, ∀ s ∈ T.graph.domain e, T.IsOverPoint Z j e s →
    ν e s = ((framedPoint Z j).1.2.1, (framedPoint Z j).1.2.2, 0)

/-- The squares of the coupons climb from bottom base to top base. -/
def IsClimbing (T : SkeinDiagram X Y) : Prop :=
  ∀ c, ∀ q ∈ unitSquare, 0 < (spaceDeriv (T.graph.coupon c) q (0, 1)).2.2

theorem Icc_subset_domain (T : SkeinDiagram X Y) (e : T.graph.Strand) :
    Icc (0 : ℝ) 1 ⊆ T.graph.domain e := by
  rcases e with i | i
  exacts [subset_univ _, le_rfl]

/-- Every point of a strand has a parameter in the unit interval. -/
theorem exists_mem_Icc_band_eq (T : SkeinDiagram X Y) (e : T.graph.Strand) {t : ℝ}
    (ht : t ∈ T.graph.domain e) : ∃ s ∈ Icc (0 : ℝ) 1, T.graph.band e t = T.graph.band e s := by
  rcases e with i | i
  · refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    rw [← T.graph.band_inl_add_int i (Int.fract t) ⌊t⌋, Int.fract_add_floor]
  · exact ⟨t, ht, rfl⟩

/-- A smooth curve on the line that continues a strand has its velocities. -/
theorem spaceDeriv_eq_velocity {T : SkeinDiagram X Y} {e : T.graph.Strand} {γ : ℝ → M × ℝ}
    (hγ : ContMDiff 𝓘(ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ γ)
    (h : ∀ s ∈ T.graph.domain e, γ s = T.graph.curve e s) {s : ℝ} (hs : s ∈ T.graph.domain e) :
    spaceDeriv γ s 1 = triple (T.graph.velocity e s) := by
  have hd := hγ.mdifferentiableAt (x := s) (by simp)
  have hw := mfderivWithin_congr (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) h (h s hs)
  rw [mfderivWithin_eq_mfderiv (T.graph.uniqueMDiffOn_domain e s hs) hd] at hw
  rw [RibbonGraphB.spaceDeriv_eq_mfderiv hd]
  exact congrArg triple (DFunLike.congr_fun hw (1 : ℝ))

/-- Near a free end the strand is vertical over one point of its face. -/
theorem exists_eventually_isOverPoint [T2Space M] (T : SkeinDiagram X Y) {i : Fin T.graph.numEdges}
    {b : Fin 2} {k : Fin T.graph.numEnds} (hk : T.graph.endpoint (i, b) = Sum.inr k) :
    ∃ (top : Bool) (j : Fin (if top then Y else X).size),
      (T.graph.edge i ((b : ℕ) : ℝ)).proj.2 = level top ∧
        ∀ᶠ s in 𝓝[Icc 0 1] ((b : ℕ) : ℝ), T.IsOverPoint (if top then Y else X) j (Sum.inr i) s := by
  obtain ⟨η, hη⟩ := T.collar
  have hb := Canon.arcEnd_mem_Icc b
  obtain ⟨top, htop⟩ : ∃ top, (T.graph.edge i ((b : ℕ) : ℝ)).proj.2 = level top :=
    (T.free_end i b k hk).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  have hc : ContinuousWithinAt (T.graph.curve (Sum.inr i)) (Icc 0 1) ((b : ℕ) : ℝ) :=
    (T.graph.contMDiffOn_curve (Sum.inr i)).continuousOn _ hb
  have hev : ∀ᶠ s in 𝓝[Icc 0 1] ((b : ℕ) : ℝ),
      ∃ j, T.IsOverPoint (if top then Y else X) j (Sum.inr i) s := by
    filter_upwards [hc.snd.preimage_mem_nhdsWithin (Metric.ball_mem_nhds _ hη.1),
      self_mem_nhdsWithin] with s hs hsI
    obtain ⟨h₁, h₂⟩ := abs_lt.1 (show |(T.graph.curve (Sum.inr i) s).2 - level top| < η from
      htop ▸ hs)
    have h := SkeinDiagram.IsCollarWidth.exists_isOverPoint (T := T) hη (Sum.inr i) hsI
    cases top
    · simp only [level, Bool.false_eq_true, if_false] at h₁ h₂
      refine (h fun hm => by linarith [hm.1]).elim And.right fun hm => ?_
      linarith [hm.1.1, hη.2.1]
    · simp only [level, if_true] at h₁ h₂
      refine (h fun hm => by linarith [hm.2]).elim (fun hm => ?_) And.right
      linarith [hm.1.2, hη.2.1]
  set Z := if top then Y else X
  obtain ⟨j, hj⟩ := hev.self_of_nhdsWithin hb
  refine ⟨top, j, htop, ?_⟩
  have hother : ∀ᶠ s in 𝓝[Icc 0 1] ((b : ℕ) : ℝ),
      (T.graph.curve (Sum.inr i) s).1 ∉ (fun k => (Z.point k).proj) '' {k | k ≠ j} := by
    refine hc.fst.eventually ((Set.toFinite _).isClosed.isOpen_compl.mem_nhds ?_)
    rintro ⟨k, hk, he⟩
    exact hk (Z.injective_proj (he.trans hj.1))
  filter_upwards [hev, hother] with s ⟨k, hk⟩ hs
  obtain rfl : k = j := not_not.1 fun hne => hs ⟨k, hne, hk.1.symm⟩
  exact hk

/-- Every point of a face is the place of a free end. -/
theorem exists_end_of_mem_boundaryOf (T : SkeinDiagram X Y) {top : Bool}
    {a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool}
    (ha : a ∈ (if top then boundaryOf Y else boundaryOf X).pts) :
    ∃ (i : Fin T.graph.numEdges) (b : Fin 2) (k : Fin T.graph.numEnds),
      T.graph.endpoint (i, b) = Sum.inr k ∧
        (T.graph.edge i ((b : ℕ) : ℝ)).proj = (a.1.proj, level top) := by
  obtain ⟨η, hη⟩ := T.collar
  have hsub : ∀ d ∈ ((X.column (CouponColour C) (Icc 0 η)).union
      (Y.column (CouponColour C) (Icc (1 - η) 1))).ribbons,
      ∃ e, ∃ t ∈ T.graph.domain e, T.graph.curve e t = d.1.proj := fun d hd => by
    rw [← hη.2.2] at hd
    obtain ⟨⟨e, t, ht, r, -, rfl⟩, -⟩ := hd
    exact ⟨e, t, ht, rfl⟩
  obtain ⟨e, t, ht, he⟩ :
      ∃ e, ∃ t ∈ T.graph.domain e, T.graph.curve e t = (a.1.proj, level top) := by
    cases top <;> obtain ⟨j, rfl⟩ := ha
    · exact hsub _ (.inl ⟨j, 0, ⟨le_rfl, hη.1.le⟩, 1, one_pos, rfl⟩)
    · exact hsub _ (.inr ⟨j, 1, ⟨sub_le_self 1 hη.1.le, le_rfl⟩, 1, one_pos, rfl⟩)
  obtain ⟨i, b, rfl, rfl, k, hk⟩ := T.exists_free_of_height_eq ht
    (by rw [he]; cases top <;> simp [level])
  exact ⟨i, b, k, hk, he⟩

/-- The ends along one side of a coupon are at increasing places inside it. -/
theorem exists_sortedLT_forall₂ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] (T : EmbeddedRibbonGraph C (CouponColour C) I N)
    {c : Fin T.numCoupons} {top : Bool} {P : Fin (T.numLoops + T.numEdges) × Bool → ℝ → Prop}
    (h : ∀ p : (T.label c).Port, p.isRight = top →
      P (T.portBase ⟨c, p⟩) ((T.label c).portPoint p).1) :
    ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ P (T.portBases c top) xs := by
  have key : ∀ {n : ℕ} {f : Fin n → Fin (T.numLoops + T.numEdges) × Bool},
      (∀ j : Fin n, P (f j) (((j : ℕ) + 1 : ℝ) / (n + 1))) → ∃ xs : List ℝ, xs.SortedLT ∧
        (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧ List.Forall₂ P (List.ofFn f) xs := fun {n f} hf => by
    refine ⟨List.ofFn fun j : Fin n => ((j : ℕ) + 1 : ℝ) / (n + 1),
      List.sortedLT_ofFn_iff.2 fun i j hij => ?_, List.forall_mem_ofFn_iff.2 fun j => ?_,
      List.forall₂_iff_get.2 ⟨by simp, fun i h₁ h₂ => by simpa using hf _⟩⟩
    · gcongr
      exact hij
    · have hj : ((j : ℕ) + 1 : ℝ) < n + 1 := by exact_mod_cast Nat.succ_lt_succ j.2
      exact ⟨by positivity, (div_lt_one (by positivity)).2 hj⟩
  cases top
  exacts [key fun j => h (Sum.inl j) rfl, key fun j => h (Sum.inr j) rfl]

namespace IsNormalFraming

variable {T : SkeinDiagram X Y} {γ : T.graph.Strand → ℝ → M × ℝ}
  {ν : T.graph.Strand → ℝ → ℝ × ℝ × ℝ} (h : IsNormalFraming T γ ν)
include h

/-- The curves are smooth. -/
theorem contMDiff (e : T.graph.Strand) :
    ContMDiff 𝓘(ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ (γ e) := fun s =>
  (contMDiffWithinAt_univ.1 (h.smooth e s).base).prodMk (h.height e).contMDiff.contMDiffAt

/-- The velocities of the curves are those of the strands. -/
theorem spaceDeriv_eq (e : T.graph.Strand) {s : ℝ} (hs : s ∈ T.graph.domain e) :
    spaceDeriv (γ e) s 1 = triple (T.graph.velocity e s) :=
  spaceDeriv_eq_velocity (h.contMDiff e) (h.curve_eq e) hs

/-- The points of a strand with their normals are those with their band vectors. -/
theorem isSamePoint {e : T.graph.Strand} {s : ℝ} (hs : s ∈ T.graph.domain e) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (c : ℝ) : IsSamePoint
      (T.graph.band e s, ⟨T.graph.curve e s, a • T.graph.velocity e s⟩, T.graph.strandColour e)
      (γ e s, (a * outward true) • spaceDeriv (γ e) s 1, b • ν e s + c • spaceDeriv (γ e) s 1,
        T.graph.strandColour e) where
  proj_eq := (h.curve_eq e s hs).symm
  direction_eq := by
    rw [h.spaceDeriv_eq e hs, outward, if_pos rfl, mul_one]
    exact map_smul triple a _
  colour_eq := rfl
  det3_pos := by
    dsimp only
    rw [h.spaceDeriv_eq e hs, outward, if_pos rfl, mul_one,
      RibbonSkein.OtherBridge.det3_smul_left_add]
    exact mul_pos (mul_pos ha hb) (h.det3_pos e s hs)

/-- An end at a coupon is a leg of the coupon. -/
theorem isSurfaceLegAt {i : Fin T.graph.numEdges} {b : Fin 2} {c : Fin T.graph.numCoupons}
    {p : (T.graph.label c).Port} (hp : T.graph.endpoint (i, b) = Sum.inl ⟨c, p⟩) :
    IsSurfaceLegAt (γ (Sum.inr i)) (ν (Sum.inr i)) (T.graph.coupon c) (decide (b = 1)) p.isRight
      ((T.graph.label c).portPoint p).1 := by
  obtain ⟨-, hdir, hproj, a, β, ha, hab, hvel, hband⟩ := T.graph.attached i b c p hp
  obtain ⟨hsq, hlev⟩ := portPoint_mem p
  have hpt : ((((T.graph.label c).portPoint p).1, level p.isRight) : ℝ × ℝ) =
      (T.graph.label c).portPoint p := Prod.ext rfl hlev.symm
  have hb : ((b : ℕ) : ℝ) ∈ T.graph.domain (Sum.inr i) := Canon.arcEnd_mem_Icc b
  have hκ : ∀ w, spaceDeriv (T.graph.coupon c) ((T.graph.label c).portPoint p) w =
      triple (Canon.differential 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (T.graph.coupon c)
        ((T.graph.label c).portPoint p) w) := fun w =>
    RibbonGraphB.spaceDeriv_eq_mfderiv ((T.graph.smooth_coupon c).mdifferentiableAt (by simp)) w
  have h1 : spaceDeriv (γ (Sum.inr i)) ((b : ℕ) : ℝ) 1 =
      a • spaceDeriv (T.graph.coupon c) ((T.graph.label c).portPoint p) (0, 1) := by
    rw [h.spaceDeriv_eq _ hb, hκ, ← map_smul]
    exact congrArg triple hvel
  have h2 : triple (bandVector T (Sum.inr i) ((b : ℕ) : ℝ)) =
      β • spaceDeriv (T.graph.coupon c) ((T.graph.label c).portPoint p) (1, 0) := by
    rw [hκ, ← map_smul]
    exact congrArg triple hband
  have hpos := h.det3_pos (Sum.inr i) _ hb
  rw [← h.spaceDeriv_eq _ hb, h1, h2, RibbonSkein.OtherBridge.det3_smul_swap] at hpos
  unfold IsSurfaceLegAt
  simp only [hpt, level_decide b]
  refine ⟨(h.curve_eq _ _ hb).trans hproj, ⟨0, -outward (decide (b = 1)) * a * outward p.isRight,
    ?_, ?_⟩, ?_⟩
  · rw [hdir]
    rcases p with j | j
    · simp only [Canon.CouponLabel.portEnd, Sum.elim_inl] at ha
      cases hb : (((T.graph.label c).bottom).get j).2 <;>
        simp_all [Canon.CouponLabel.arrives, outward]
    · simp only [Canon.CouponLabel.portEnd, Sum.elim_inr] at ha
      cases hb : (((T.graph.label c).top).get j).2 <;>
        simp_all [Canon.CouponLabel.arrives, outward]
  · have ho : outward p.isRight * outward p.isRight = 1 := by
      cases p.isRight <;> simp [outward]
    rw [h1, zero_smul, zero_add, smul_smul]
    congr 1
    rw [mul_assoc _ (outward p.isRight), ho, mul_one]
  · exact pos_of_mul_pos_right hpos (neg_nonneg.2 hab.le)

/-- A free end is a vertical end at its point of a face. -/
theorem exists_free_end [T2Space M] {i : Fin T.graph.numEdges} {b : Fin 2}
    {k : Fin T.graph.numEnds} (hk : T.graph.endpoint (i, b) = Sum.inr k) :
    ∃ top, ∃ a ∈ (if top then boundaryOf Y else boundaryOf X).pts,
      T.graph.edgeColour i = a.2.1 ∧
      a.2.2 = T.graph.openGraph.upward (T.graph.ribbonEquiv (Sum.inr i), decide (b = 1)) top ∧
      IsSurfaceVerticalEnd (γ (Sum.inr i)) (ν (Sum.inr i)) (decide (b = 1)) top a.1 := by
  have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := Canon.arcEnd_mem_Icc b
  obtain ⟨top, j, htop, hev⟩ := exists_eventually_isOverPoint T hk
  have hj := hev.self_of_nhdsWithin hb
  have hν : ∀ s ∈ Icc (0 : ℝ) 1, T.IsOverPoint (if top then Y else X) j (Sum.inr i) s →
      ν (Sum.inr i) s = _ := h.vertical _ (by cases top <;> simp) j (Sum.inr i)
  refine ⟨top, framedPoint (if top then Y else X) j, ?_, hj.2.2.1, ?_, ?_⟩
  · cases top
    exacts [⟨j, rfl⟩, ⟨j, rfl⟩]
  · obtain ⟨-, -, -, r, hr, hv⟩ := hj
    have hd := SkeinDiagram.derivWithin_height_pos T i b htop (by cases top <;> simp [level])
    have hs : _ = derivWithin (fun u => (T.graph.edge i u).proj.2) (Icc 0 1) ((b : ℕ) : ℝ) :=
      SkeinDiagram.velocity_snd (T := T) (Sum.inr i) hb
    rw [← hs, hv] at hd
    show (if top then Y else X).upward j = ((decide (b = 1) == true) == top)
    cases hu : (if top then Y else X).upward j <;> fin_cases b <;> cases top <;>
      simp_all [level] <;> linarith
  · rw [IsSurfaceVerticalEnd, level_decide]
    refine ⟨?_, hν _ hb hj, ?_⟩
    · rw [h.curve_eq (Sum.inr i) _ hb]
      exact Prod.ext hj.1 htop
    · filter_upwards [hev, self_mem_nhdsWithin] with s hs hsI
      exact ⟨(congrArg Prod.fst (h.curve_eq (Sum.inr i) s hsI)).trans hs.1,
        (hν s hsI hs).trans (hν _ hb hj).symm⟩

variable [T2Space M] [IsOrientedAtlas M] (hT : IsClimbing T)

/-- **The diagram given by the normals.** -/
def diagram : SurfaceDiagram (⊤ : Opens M) (boundaryOf X) (boundaryOf Y) where
  graph := T.graph.openGraph
  colouring := openColouring T.graph
  strand ρ := γ (T.graph.ribbonEquiv.symm ρ)
  framing ρ := ν (T.graph.ribbonEquiv.symm ρ)
  plaque := T.graph.coupon
  boundary_covered top a ha := by
    obtain ⟨i, b, k, hk, ha⟩ := exists_end_of_mem_boundaryOf T ha
    refine ⟨_, T.graph.isFree_openGraph hk, ?_⟩
    rw [Equiv.symm_apply_apply, level_decide, h.curve_eq (Sum.inr i) _ (Canon.arcEnd_mem_Icc b)]
    exact ha
  plaque_upward := hT
  strand_contMDiff ρ := ⟨(h.contMDiff _).fst, h.height _⟩
  framing_contMDiff ρ := ⟨fun s => contMDiffWithinAt_univ.1 (h.smooth _ s).horizontal,
    contDiff_iff_contDiffAt.2 fun s => contDiffWithinAt_univ.1 (h.smooth _ s).vertical⟩
  plaque_contMDiff c := ⟨(T.graph.smooth_coupon c).fst, (T.graph.smooth_coupon c).snd.contDiff⟩
  framing_independent ρ s hs := by
    rw [h.spaceDeriv_eq _ (Icc_subset_domain T _ hs)]
    exact RibbonSkein.OtherBridge.linearIndependent_of_det3_ne_zero
      (h.det3_pos _ s (Icc_subset_domain T _ hs)).ne'
  plaque_immersion c q hq w w' he := by
    have hd := (T.graph.smooth_coupon c).mdifferentiableAt (x := q) (by simp)
    rw [RibbonGraphB.spaceDeriv_eq_mfderiv hd, RibbonGraphB.spaceDeriv_eq_mfderiv hd] at he
    exact T.graph.immersed_coupon c q (unitSquare_eq ▸ hq) (triple.injective he)
  annular_periodic ρ hρ := by
    obtain ⟨i | i, rfl⟩ := T.graph.ribbonEquiv.surjective ρ
    · rw [Equiv.symm_apply_apply]
      refine ⟨fun s => ?_, h.periodic i⟩
      rw [h.curve_eq _ _ (mem_univ _), h.curve_eq _ _ (mem_univ _)]
      exact congrArg Bundle.TotalSpace.proj (T.graph.isFramedLinkBand.periodic i s)
    · simp [T.graph.annular_openGraph] at hρ
  strand_injective ρ ρ' s s' hs hs' he := by
    have hd := Icc_subset_domain T (T.graph.ribbonEquiv.symm ρ) hs
    have hd' := Icc_subset_domain T (T.graph.ribbonEquiv.symm ρ') hs'
    rw [h.curve_eq _ s hd, h.curve_eq _ s' hd'] at he
    obtain ⟨e, k, rfl, hk, -⟩ := T.graph.exists_shift_of_curve_eq hd hd' he
    refine ⟨T.graph.ribbonEquiv.symm.injective e, ?_⟩
    by_cases hk0 : k = 0
    · exact .inl (by simp [hk0])
    have hρ : T.graph.openGraph.annular ρ = true := by
      cases hi : T.graph.ribbonEquiv.symm ρ with
      | inl i => exact congrArg Sum.isLeft hi
      | inr i => exact absurd (hk i hi) hk0
    refine .inr ⟨hρ, ?_⟩
    have h1 : k ≤ 1 := by exact_mod_cast (by linarith [hs.1, hs'.2] : (k : ℝ) ≤ 1)
    have h2 : -1 ≤ k := by exact_mod_cast (by linarith [hs.2, hs'.1] : (-1 : ℝ) ≤ k)
    obtain rfl | rfl : k = 1 ∨ k = -1 := by omega
    all_goals simp
  plaque_injective c c' q q' hq hq' he :=
    Prod.mk.inj (@T.graph.injOn_coupon (c, q) (unitSquare_eq ▸ hq) (c', q')
      (unitSquare_eq ▸ hq') he)
  strand_plaque ρ c s q hs hq he := by
    have hd := Icc_subset_domain T (T.graph.ribbonEquiv.symm ρ) hs
    rw [h.curve_eq _ s hd] at he
    obtain ⟨i, b, p, hi, rfl, hp, rfl⟩ :=
      T.graph.exists_port_of_curve_eq_coupon hd (unitSquare_eq ▸ hq) he
    obtain rfl := (Equiv.symm_apply_eq _).1 hi
    exact ⟨decide (b = 1), p.isRight,
      T.graph.mem_portBases.2 ⟨p, rfl, T.graph.portBase_of_endpoint hp⟩, (level_decide b).symm,
      (portPoint_mem p).2⟩
  legs_attached c top := exists_sortedLT_forall₂ T.graph fun p hp => by
    subst hp
    simp only [EmbeddedRibbonGraph.portBase, Equiv.symm_apply_apply]
    exact h.isSurfaceLegAt (i := (T.graph.endpoint.symm (Sum.inl ⟨c, p⟩)).1)
      (b := (T.graph.endpoint.symm (Sum.inl ⟨c, p⟩)).2) (T.graph.endpoint.apply_symm_apply _)
  strand_mem ρ s hs he := by
    have hd := Icc_subset_domain T (T.graph.ribbonEquiv.symm ρ) hs
    rw [h.curve_eq _ s hd]
    obtain ⟨η, hη⟩ := T.collar
    obtain ⟨h0, h1⟩ := SkeinDiagram.IsCollarWidth.height_mem (T := T) hη _ hd
    have hne : ¬((T.graph.curve (T.graph.ribbonEquiv.symm ρ) s).2 = 0 ∨
        (T.graph.curve (T.graph.ribbonEquiv.symm ρ) s).2 = 1) := fun hm => by
      obtain ⟨i, b, hi, rfl, k, hk⟩ := T.exists_free_of_height_eq hd hm
      obtain rfl := (Equiv.symm_apply_eq _).1 hi
      exact he _ (T.graph.isFree_openGraph hk) (level_decide b).symm
    exact ⟨trivial, h0.lt_of_ne fun h => hne (.inl h.symm), h1.lt_of_ne fun h => hne (.inr h)⟩
  plaque_mem c q hq := by
    obtain ⟨η, hη⟩ := T.collar
    have := SkeinDiagram.IsCollarWidth.coupon_mem (T := T) hη c (p := q) (unitSquare_eq ▸ hq)
    exact ⟨trivial, hη.1.trans this.1, this.2.trans (sub_lt_self 1 hη.1)⟩
  free_end b hb := by
    obtain ⟨i, b', k, rfl, hk⟩ := T.graph.exists_end_of_isFree hb
    obtain ⟨top, a, ha, hc, hu, hv⟩ := h.exists_free_end hk
    refine ⟨top, a, ha, ?_, hu, ?_⟩
    · exact (congrArg T.graph.strandColour
        (T.graph.ribbonEquiv.symm_apply_apply (Sum.inr i))).trans hc
    · rwa [Equiv.symm_apply_apply]

/-- **The diagram given by the normals has the figure of the diagram.** -/
theorem isFigureOf : IsFigureOf T.picture (h.diagram hT).figure where
  exists_ribbon := by
    rintro _ ⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩
    have hd := Icc_subset_domain T (T.graph.ribbonEquiv.symm ρ) hs
    refine ⟨_, ⟨T.graph.ribbonEquiv.symm ρ, s, hd, a, ha, rfl⟩, h.isSamePoint hd ha hb c⟩
  exists_normal := by
    rintro _ ⟨e, t, ht, r, hr, rfl⟩
    obtain ⟨s, hs, hb⟩ := exists_mem_Icc_band_eq T e ht
    have hd := Icc_subset_domain T e hs
    have hv := T.graph.velocity_eq_of_curve_eq ht hd (congrArg Bundle.TotalSpace.proj hb)
    refine ⟨_, ⟨T.graph.ribbonEquiv e, s, hs, r, hr, 1, one_pos, 0, rfl⟩, ?_⟩
    have key : ∀ e', e' = e → IsSamePoint
        (T.graph.band e t, ⟨T.graph.curve e t, r • T.graph.velocity e t⟩, T.graph.strandColour e)
        (γ e' s, (r * outward true) • spaceDeriv (γ e') s 1,
          (1 : ℝ) • ν e' s + (0 : ℝ) • spaceDeriv (γ e') s 1, T.graph.strandColour e') := by
      rintro _ rfl
      rw [EmbeddedRibbonGraph.curve, hb, hv]
      exact h.isSamePoint hd hr one_pos 0
    exact key _ (T.graph.ribbonEquiv.symm_apply_apply e)
  coupons_eq := by
    refine congrArg (fun A =>
      FurtherNotions.CouponTurn.forgetParameters ((h.diagram hT).figure.1, A)) ?_
    refine (range_comp _ _).symm.trans (congrArg range (funext fun c => Prod.ext rfl ?_))
    exact (RibbonSkein.OtherBridge.arrow_mk_eqToHom_comp _ _ _).symm

end IsNormalFraming

end Links5.SurfaceSkein

end
