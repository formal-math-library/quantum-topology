import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.EdgeSlamDunk
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SlamFinger
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.TameTree

/-!
# Slam-dunks at two edges of a star

In the coordinates of two edges of the star at the node, lines beside the ovals at the node go,
under one surgery on the four ovals of the two edges which gives space back, to fingers round
those ovals.

## Main definitions

* `Canon.Clasper.IsStarFinger`: the graphs before and after the slam-dunk at one edge

## Main results

* `Canon.Clasper.exists_starSlam`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Clasper

open UnknotTube (V)
open ClasperModels (starEdge starEdge_apply nodeTurnEquiv threeLeaves)
open SlamDunk (pairTube shiftMap)

/-- The curve over the height with distance `G` from the node, in the plane of the oval at the
node of the edge `i` of the star, up to height `Y`. -/
def edgeGraph (i : Fin 3) (G : ℝ → ℝ) (Y : ℝ) : Set V :=
  (fun t => nodeTurn i (planePoint (G t) t)) '' Icc (-Y) Y

/-- The starting curves `G₀` pass between the oval at the node and far out, the curves `G₁` pass
it on the other side inside `O`; both stay at `h` from height `Y` on and keep their order. -/
structure IsStarFinger (i : Fin 3) (O : Set V) {m : ℕ} (h : Fin m → ℝ) (Y : ℝ)
    (G₀ G₁ : Fin m → ℝ → ℝ) : Prop where
  contDiff : ∀ k, ContDiff ℝ ∞ (G₀ k) ∧ ContDiff ℝ ∞ (G₁ k)
  eq_const : ∀ k t, Y ≤ |t| → G₀ k t = h k ∧ G₁ k t = h k
  lt : ∀ k l, k < l → ∀ t, G₀ k t < G₀ l t ∧ G₁ k t < G₁ l t
  start_mem : ∀ k t, 5 ≤ G₀ k t ∧ G₀ k t ≤ h k
  start_right : ∀ k t, ∀ x ∈ ClaspModel.leftOval, x 1 = t → x 0 + 10 < G₀ k t
  zero_lt : ∀ k, G₁ k 0 < -3 / 2
  notMem : ∀ k t, nodeTurn i (planePoint (G₁ k t) t) ∉ starEdge i '' ClaspModel.leftOval
  mem_or : ∀ k t, nodeTurn i (planePoint (G₁ k t) t) ∈ O ∨ 1 < |t| ∧ G₁ k t = G₀ k t

/-- The open set may be enlarged. -/
theorem IsStarFinger.mono {i : Fin 3} {O O' : Set V} {m : ℕ} {h : Fin m → ℝ} {Y : ℝ}
    {G₀ G₁ : Fin m → ℝ → ℝ} (hF : IsStarFinger i O h Y G₀ G₁) (hOO : O ⊆ O') :
    IsStarFinger i O' h Y G₀ G₁ :=
  { hF with mem_or := fun k t => (hF.mem_or k t).imp_left fun h => hOO h }

/-- The chart of an edge of the star as a homeomorphism of space. -/
def starEdgeHomeomorph (i : Fin 3) : V ≃ₜ V :=
  (nodeTurnEquiv i).toHomeomorph.trans (Homeomorph.addLeft (nodeTurn i !₂[10, 0, 0]))

/-- A point of the plane of the oval at the node, from the node and from the middle of the
edge. -/
theorem starEdge_planePoint (i : Fin 3) (x y : ℝ) :
    starEdge i (planePoint x y) = nodeTurn i (planePoint (x + 10) y) := by
  rw [starEdge_apply]
  congr 1

/-- The slam-dunk at one edge of the star carries curves to fingers. -/
theorem exists_edgeSlamFinger (i : Fin 3) {O : Set V} (hO : IsOpen O)
    (hB : starEdge i '' ClaspModel.leftOval ⊆ O) (hA : starEdge i '' ovalDisc true ⊆ O)
    {m : ℕ} {h : Fin m → ℝ} (hmono : StrictMono h) (hh : ∀ k, 12 < h k) {Y : ℝ} (hY : 1 < Y) :
    ∃ (τ σ : Bool → Circle × ℂ → V) (ψ : V → V) (K : Set V) (G₀ G₁ : Fin m → ℝ → ℝ),
      IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3) τ σ ψ ∧
      (IsCompact K ∧ K ⊆ O ∧ ∀ p ∉ K, ψ p = p) ∧
      (∀ b, range (τ b) ⊆ K ∧ coreCircle (τ b) = starEdge i '' oval b ∧
        ∀ z (t : ℝ), ∃ x ∈ ovalWindow b, (|x 1| < 2 ∧ |x 2| < 2) ∧
          endCoord true b x 2 = 0 ∧ τ b (z, (t : ℂ)) = starEdge i x) ∧
      IsStarFinger i O h Y G₀ G₁ ∧
      ∀ k, ψ '' edgeGraph i (G₀ k) Y = edgeGraph i (G₁ k) Y := by
  have he : IsPositiveEmbeddingOn (standardOrientation 3) univ (starEdge i) :=
    threeLeaves.edgeChart_isPositiveEmbeddingOn i
  have hinj : Injective (starEdge i) := (starEdgeHomeomorph i).injective
  have hcont : Continuous (starEdge i) := (starEdgeHomeomorph i).continuous
  obtain ⟨Φ, g, R, G₀, G₁, ⟨hΦ, hΦO, hre, hone, hcirc⟩, ⟨hR, hg, hfar⟩, hsm, hord, hstart, hend,
    himg⟩ := exists_slamFinger (hO.preimage hcont) (image_subset_iff.1 hB) (image_subset_iff.1 hA)
      (x₀ := fun k => h k - 10) (fun k l hkl => by linarith [hmono hkl])
      (fun k => by linarith [hh k]) hY
  have hT := hΦ.comp_of_subset (o₁ := standardOrientation 3) (ψ := starEdge i) (subset_univ _)
    he.injOn
    (fun p _ => isLocalDiffeomorphAt_of_injOn isOpen_univ he.2.1 he.injOn
      (fun y hy => PreservesOrientation.bijective (E := V) (F := V) (he.preservesOrientationAt hy))
      (mem_univ p))
    fun p hp => he.preservesOrientationAt hp
  set Ψ : Circle × ℂ → V := starEdge i ∘ Φ
  obtain ⟨ψ, hψ, hψΨ, hfix⟩ := SlamDunk.exists_isFramedSurgeryGluing_shiftMap hT hR hg hfar
  obtain ⟨hzero, hreal, hmer, hnorm⟩ := SlamDunk.pairTube_props
  -- the two cores and their planes
  have hov : ∀ b, range (fun z => Φ (pairTube b (z, 0))) = oval b := by
    rintro (_ | _)
    · simpa only [(hzero _).1] using hΦ.range_core
    · simpa only [(hzero _).2] using hcirc
  have hplane : ∀ b z (t : ℝ), endCoord true b (Φ (pairTube b (z, (t : ℂ)))) 2 = 0 := by
    rintro (_ | _) z t
    · obtain ⟨s, hs⟩ := hreal z t
      rw [hs]
      simpa [endCoord] using hre z s
    · rw [← Prod.mk.eta (p := pairTube true (z, (t : ℂ))), hmer z t]
      simpa [endCoord] using hone _
  obtain ⟨τ, σ, hτ, hrange, hcore, hline⟩ := hψ.exists_thin
    (W := fun b => Ψ '' (Φ ⁻¹' (ovalWindow b ∩ {x | |x 1| < 2 ∧ |x 2| < 2})))
    (fun b => hT.isOpenEmbedding.isOpenMap _
      (((isOpen_ovalWindow b).inter ((isOpen_lt (UnknotTube.contDiff_coord 1).continuous.abs
        continuous_const).inter (isOpen_lt (UnknotTube.contDiff_coord 2).continuous.abs
          continuous_const))).preimage hΦ.isOpenEmbedding.continuous))
    fun b => by
      rintro _ ⟨z, rfl⟩
      have hz : Φ (pairTube b (z, 0)) ∈ oval b := hov b ▸ mem_range_self z
      obtain ⟨⟨h2, -, h1⟩, hw⟩ := oval_subset b hz
      refine ⟨_, ⟨hw, ?_⟩, rfl⟩
      cases b <;> simp [endCoord] at h1 h2 <;>
        exact ⟨by first | linarith | (rw [h2, abs_zero]; norm_num),
          by first | linarith | (rw [h2, abs_zero]; norm_num)⟩
  set K : Set V := Ψ '' {q | ‖q.2‖ ≤ R}
  have hK : IsCompact K := by
    have : {q : Circle × ℂ | ‖q.2‖ ≤ R} = univ ×ˢ Metric.closedBall (0 : ℂ) R := by ext q; simp
    exact (this ▸ isCompact_univ.prod (isCompact_closedBall _ _)).image
      hT.isOpenEmbedding.continuous
  -- the map in the coordinates of the edge
  have hext : ∀ p, ψ (starEdge i p) =
      starEdge i (Function.extend Φ (Φ ∘ shiftMap g) id p) := fun p => by
    by_cases hp : p ∈ range Φ
    · obtain ⟨q, rfl⟩ := hp
      rw [hΦ.isOpenEmbedding.injective.extend_apply]
      exact hψΨ q
    · rw [extend_apply' _ _ _ (by rwa [mem_range] at hp), id,
        hfix _ fun ⟨q, _, hq⟩ => hp ⟨q, hinj hq⟩]
  have hgraph : ∀ G : ℝ → ℝ, edgeGraph i (fun t => G t + 10) Y = starEdge i '' planeGraph G Y :=
    fun G => by simp [edgeGraph, planeGraph, image_image, starEdge_planePoint]
  refine ⟨τ, σ, ψ, K, fun k t => G₀ k t + 10, fun k t => G₁ k t + 10, hτ,
    ⟨hK, ?_, fun p hp => hfix p hp⟩, fun b => ⟨?_, ?_, fun z t => ?_⟩,
    { contDiff := fun k => ⟨(hsm k).1.add contDiff_const, (hsm k).2.1.add contDiff_const⟩
      eq_const := fun k t ht => by
        obtain ⟨e₀, e₁⟩ := (hsm k).2.2 t ht
        constructor <;> linarith
      lt := fun k l hkl t => by
        obtain ⟨e₀, e₁⟩ := hord k l hkl t
        constructor <;> linarith
      start_mem := fun k t => by
        obtain ⟨e₀, e₁, -⟩ := hstart k t
        constructor <;> linarith
      start_right := fun k t x hx hx1 => by linarith [(hstart k t).2.2 x hx hx1]
      zero_lt := fun k => by linarith [(hend k).1]
      notMem := fun k t => by
        rw [← starEdge_planePoint, hinj.mem_set_image]
        exact ((hend k).2 t).1
      mem_or := fun k t => by
        refine ((hend k).2 t).2.imp (fun e => ?_) fun e => ⟨e.1, by rw [e.2]⟩
        rwa [← starEdge_planePoint] }, fun k => ?_⟩
  · rintro _ ⟨q, -, rfl⟩
    exact hΦO (mem_range_self q)
  · rintro _ ⟨p, rfl⟩
    obtain ⟨q, hq⟩ := (hrange b (mem_range_self p)).2
    exact ⟨pairTube b q, (hnorm _ _).trans hR, hq⟩
  · rw [hcore b, ← hov b, ← range_comp]
    rfl
  · obtain ⟨s, hs⟩ := hline b z t
    obtain ⟨q, hq, hq'⟩ := (hrange b (mem_range_self (z, (t : ℂ)))).1
    rw [hs] at hq'
    have e' : q = pairTube b (z, (s : ℂ)) := hT.isOpenEmbedding.injective hq'
    exact ⟨Φ q, hq.1, hq.2, e' ▸ hplane b z s, by rw [hs, ← hq']; rfl⟩
  · rw [hgraph, hgraph, image_image, ← himg k, image_image]
    exact image_congr fun p _ => hext p

/-- A point of the left oval on the axis is one of its two ends. -/
theorem eq_end_of_mem_leftOval {p : V} (hp : p ∈ ClaspModel.leftOval) (h1 : p 1 = 0) :
    p 0 = 3 / 2 ∨ p 0 = -23 / 2 := by
  have h := (ClaspModel.mem_leftOval.1 hp).2
  rw [h1, zero_pow two_ne_zero, zero_div, add_zero] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show (p 0 + 5) ^ 2 = (13 / 2) ^ 2 by linarith) with e | e
  · left; linarith
  · right; linarith

/-- Disjoint open sets about the ovals and discs of the second and of the third edge, inside the
slabs of their planes. -/
theorem exists_starSlam_nhds :
    ∃ U : Fin 2 → Set V, (∀ j, IsOpen (U j) ∧
      starEdge j.succ '' (ClaspModel.leftOval ∪ ovalDisc true) ⊆ U j) ∧
      Disjoint (U 0) (U 1) ∧ (∀ p ∈ U 0, |p 2| < 2) ∧ ∀ p ∈ U 1, |p 1| < 2 := by
  set A : Fin 2 → Set V := fun j => starEdge j.succ '' (ClaspModel.leftOval ∪ ovalDisc true)
  have hclosed : ∀ j, IsClosed (A j) := fun j => by
    rw [show A j = starEdgeHomeomorph j.succ '' (ClaspModel.leftOval ∪ ovalDisc true) from rfl,
      Homeomorph.isClosed_image]
    have c := fun i => (UnknotTube.contDiff_coord i).continuous
    have e := continuous_endCoord_apply true true
    have hround : IsClosed roundOval :=
      (isClosed_eq (c 2) continuous_const).inter
        (isClosed_eq (((c 0).sub continuous_const).pow 2 |>.add ((c 1).pow 2)) continuous_const)
    refine (oval_eq.1 ▸ hround.preimage (widen.symm.continuous.comp ?_) :
      IsClosed ClaspModel.leftOval).union ?_
    · obtain ⟨L, -, hL, -⟩ := exists_endCoord_affine true false
      exact hL.continuous
    · exact (isClosed_eq (e 2) continuous_const).inter
        ((isClosed_Icc.preimage (e 0)).inter (isClosed_le (e 1).abs continuous_const))
  have hdisj : Disjoint (A 0) (A 1) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    have e0 := congrArg (fun r : V => r 0) e
    have e1 := congrArg (fun r : V => r 1) e
    have e2 := congrArg (fun r : V => r 2) e
    simp [starEdge_apply, ClasperModels.nodeTurn_one, ClasperModels.nodeTurn_two] at e0 e1 e2
    rcases hp with hp | ⟨hp2, ⟨hp0, hp0'⟩, hp1⟩ <;> rcases hq with hq | ⟨hq2, ⟨hq0, hq0'⟩, hq1⟩
    · obtain ⟨hp2, -, hp1⟩ := ClaspModel.leftOval_bounds hp
      rcases eq_end_of_mem_leftOval hq (e0.trans hp2) with h | h <;>
        linarith [abs_le.1 hp1]
    · simp [endCoord] at hq0 hq0'
      linarith [abs_le.1 (ClaspModel.leftOval_bounds hp).2.2]
    · simp [endCoord] at hp0 hp0'
      linarith [(ClaspModel.leftOval_bounds hq).1]
    · simp [endCoord] at hp0 hp0' hq1
      linarith [abs_le.1 hq1]
  obtain ⟨U₀, U₁, hU₀, hU₁, h₀, h₁, hd⟩ := normal_separation (hclosed 0) (hclosed 1) hdisj
  have c := fun i => (UnknotTube.contDiff_coord i).continuous
  refine ⟨![U₀ ∩ {p | |p 2| < 2}, U₁ ∩ {p | |p 1| < 2}], Fin.forall_fin_two.2 ⟨?_, ?_⟩,
    hd.mono inter_subset_left inter_subset_left, fun p hp => hp.2, fun p hp => hp.2⟩
  · refine ⟨hU₀.inter (isOpen_lt (c 2).abs continuous_const), subset_inter h₀ ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    show |_| < (2 : ℝ)
    simp [starEdge_apply, ClasperModels.nodeTurn_one]
    rcases hp with hp | ⟨hp2, -⟩
    · linarith [(ClaspModel.leftOval_bounds hp).2.2]
    · simp [endCoord] at hp2
      simp [hp2]
  · refine ⟨hU₁.inter (isOpen_lt (c 1).abs continuous_const), subset_inter h₁ ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    show |_| < (2 : ℝ)
    simp [starEdge_apply, ClasperModels.nodeTurn_two]
    rcases hp with hp | ⟨-, -, hp1⟩
    · simp [(ClaspModel.leftOval_bounds hp).1]
    · simp [endCoord] at hp1
      linarith

/-- One surgery on the ovals of two edges of the star gives space back and carries curves beside
the ovals at the node in both planes to fingers round them. -/
theorem exists_starSlam {O : Set V} (hO : IsOpen O)
    (hov : ∀ j : Fin 2, starEdge j.succ '' (ClaspModel.leftOval ∪ ovalDisc true) ⊆ O)
    {m : Fin 2 → ℕ} {h : ∀ j, Fin (m j) → ℝ} (hmono : ∀ j, StrictMono (h j))
    (hh : ∀ j k, 12 < h j k) {Y : ℝ} (hY : 1 < Y) :
    ∃ (τ σ : Fin 2 × Bool → Circle × ℂ → V) (ψ : V → V) (K : Set V)
      (G₀ G₁ : ∀ j, Fin (m j) → ℝ → ℝ),
      IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3) τ σ ψ ∧
      (IsCompact K ∧ K ⊆ O ∧ ∀ p ∉ K, ψ p = p) ∧
      (∀ j b, range (τ (j, b)) ⊆ K ∧ coreCircle (τ (j, b)) = starEdge j.succ '' oval b ∧
        ∀ z (t : ℝ), ∃ x ∈ ovalWindow b, (|x 1| < 2 ∧ |x 2| < 2) ∧
          endCoord true b x 2 = 0 ∧ τ (j, b) (z, (t : ℂ)) = starEdge j.succ x) ∧
      (∀ j, IsStarFinger j.succ O (h j) Y (G₀ j) (G₁ j)) ∧
      ∀ j k, ψ '' edgeGraph j.succ (G₀ j k) Y = edgeGraph j.succ (G₁ j k) Y := by
  obtain ⟨U, hU, hd, hs₀, hs₁⟩ := exists_starSlam_nhds
  have hsub : ∀ j : Fin 2, starEdge j.succ '' (ClaspModel.leftOval ∪ ovalDisc true) ⊆ O ∩ U j :=
    fun j => subset_inter (hov j) (hU j).2
  have hloc := fun j : Fin 2 => exists_edgeSlamFinger j.succ (hO.inter (hU j).1)
    ((image_mono subset_union_left).trans (hsub j))
    ((image_mono subset_union_right).trans (hsub j)) (hmono j) (hh j) hY
  choose τ σ ψ K G₀ G₁ hψ hK hτ hF himg using hloc
  have hKd : Disjoint (K 0) (K 1) :=
    hd.mono (fun p hp => ((hK 0).2.1 hp).2) fun p hp => ((hK 1).2.1 hp).2
  obtain ⟨σ', hσ'⟩ := (hψ 0).combine_of_fixed (hψ 1)
    (fun a b => hKd.mono (hτ 0 a).1 (hτ 1 b).1)
    fun b q => (hK 0).2.2 _ fun hq => disjoint_left.1 hKd hq ((hτ 1 b).1 (mem_range_self q))
  let e : Fin 2 × Bool ≃ Bool ⊕ Bool :=
    (finTwoEquiv.prodCongr (Equiv.refl Bool)).trans (Equiv.boolProdEquivSum Bool)
  have he : Sum.elim (τ 0) (τ 1) ∘ e = fun x => τ x.1 x.2 := by
    funext ⟨j, b⟩
    fin_cases j <;> rfl
  -- the first map fixes the starting curves of the second edge, the second the fingers of the
  -- first
  have hfix₀ : ∀ k t, ψ 0 (nodeTurn 2 (planePoint (G₀ 1 k t) t)) =
      nodeTurn 2 (planePoint (G₀ 1 k t) t) := fun k t => by
    refine (hK 0).2.2 _ fun hp => ?_
    have := hs₀ _ ((hK 0).2.1 hp).2
    simp [ClasperModels.nodeTurn_two, planePoint] at this
    linarith [abs_lt.1 this, ((hF 1).start_mem k t).1]
  have hfix₁ : ∀ k t, ψ 1 (nodeTurn 1 (planePoint (G₁ 0 k t) t)) =
      nodeTurn 1 (planePoint (G₁ 0 k t) t) := fun k t => by
    refine (hK 1).2.2 _ fun hp => ?_
    rcases (hF 0).mem_or k t with h' | ⟨-, e⟩
    · exact disjoint_left.1 hd h'.2 ((hK 1).2.1 hp).2
    · have := hs₁ _ ((hK 1).2.1 hp).2
      simp [ClasperModels.nodeTurn_one, planePoint, e] at this
      linarith [abs_lt.1 this, ((hF 0).start_mem k t).1]
  refine ⟨fun x => τ x.1 x.2, σ' ∘ e, ψ 1 ∘ ψ 0, K 0 ∪ K 1, G₀, G₁, he ▸ hσ'.reindex e,
    ⟨(hK 0).1.union (hK 1).1, union_subset (fun p hp => ((hK 0).2.1 hp).1)
      fun p hp => ((hK 1).2.1 hp).1, fun p hp => ?_⟩,
    fun j b => ⟨(hτ j b).1.trans ?_, (hτ j b).2⟩,
    fun j => (hF j).mono inter_subset_left, Fin.forall_fin_two.2 ⟨fun k => ?_, fun k => ?_⟩⟩
  · rw [comp_apply, (hK 0).2.2 p fun h' => hp (.inl h'), (hK 1).2.2 p fun h' => hp (.inr h')]
  · fin_cases j
    · exact subset_union_left
    · exact subset_union_right
  · rw [image_comp, himg 0 k]
    exact (image_congr (g := id) (by rintro _ ⟨t, _, rfl⟩; exact hfix₁ k t)).trans (image_id _)
  · rw [image_comp, show ψ 0 '' edgeGraph (1 : Fin 2).succ (G₀ 1 k) Y =
        edgeGraph (1 : Fin 2).succ (G₀ 1 k) Y from
      (image_congr (g := id) (by rintro _ ⟨t, _, rfl⟩; exact hfix₀ k t)).trans (image_id _)]
    exact himg 1 k

/-- The halves of the edges of a star, in the coordinates of the edge. -/
theorem halfEdgeImage_star (k : Fin 3 → Constituent) (hk : ∀ v, k v ≠ .node) (i : Fin 3)
    (b : Bool) (S : Set V) :
    (ClasperModels.starClasper k hk).halfEdgeImage (i, b) S =
      starEdge i '' (edgeTurn b '' (joinMap true '' S) ∪ edgeTurn b '' S) := by
  rw [image_union, GraphClasper.halfEdgeImage, image_image, image_image, image_image]
  congr 1
  · cases b
    · show (fun p => ClasperModels.starChart 0 (nodeTurn i p)) '' S = _
      rw [image_image]
      refine image_congr fun p _ => ?_
      rw [ClasperModels.starChart_zero, starEdge_apply]
      congr 1
      ext l; fin_cases l <;> simp [edgeTurn, joinMap]
    · show (fun p => ClasperModels.starChart i.succ
        ((ClasperModels.starKind k i.succ).turn ⟨0, _⟩ p)) '' S = _
      rw [image_image]
      refine image_congr fun p _ => ?_
      rw [ClasperModels.turn_eq_self (by simpa [ClasperModels.starKind] using hk i),
        ClasperModels.starChart_succ, starEdge_apply]
      congr 1
      ext l; fin_cases l <;> simp [edgeTurn, joinMap]; ring
  · rw [image_image]
    rfl

/-- An oval of an edge of a star is the component of the link at that half. -/
theorem starEdge_image_oval (k : Fin 3 → Constituent) (hk : ∀ v, k v ≠ .node) (i : Fin 3)
    (b : Bool) :
    starEdge i '' oval b = (ClasperModels.starClasper k hk).halfEdgeImage (i, b) hairpin := by
  rw [halfEdgeImage_star]
  congr 1
  ext x
  constructor
  · intro hx
    rcases le_total (endCoord true b x 0) 5 with h | h
    · exact .inl ⟨_, mem_image_of_mem _ (((mem_oval true).1 (by linarith)).1 hx),
        edgeTurn_joinMap_endCoord true b x⟩
    · exact .inr ⟨_, ((mem_oval true).2 (by linarith)).1 hx,
        edgeTurn_joinMap_endCoord true b x⟩
  · rintro (⟨_, ⟨q, hq, rfl⟩, rfl⟩ | ⟨q, hq, rfl⟩)
    · refine ((mem_oval true).1 ?_).2 ?_ <;> rw [endCoord_edgeTurn_joinMap]
      exacts [hq.1, hq]
    · have e : endCoord true b (edgeTurn b q) = joinMap true q := by
        rw [← joinMap_joinMap true q, endCoord_edgeTurn_joinMap, joinMap_joinMap]
      refine ((mem_oval true).2 ?_).2 ?_ <;> rw [e]
      · simp [joinMap]
        linarith [hq.1]
      · rwa [joinMap_joinMap]

/-- The plane of an oval in its window frames that half of an edge of a star. -/
theorem starEdge_mem_framingPlane (k : Fin 3 → Constituent) (hk : ∀ v, k v ≠ .node) (i : Fin 3)
    (b : Bool) {x : V} (hx : x ∈ ovalWindow b) (hb : |x 1| < 2 ∧ |x 2| < 2)
    (h0 : endCoord true b x 2 = 0) :
    starEdge i x ∈ (ClasperModels.starClasper k hk).halfEdgeImage (i, b) framingPlane := by
  rw [halfEdgeImage_star]
  refine mem_image_of_mem _ ?_
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hy : |endCoord true b x 1| < 2 := by cases b <;> simp [endCoord, hb.1, hb.2]
  rw [abs_lt] at hy
  rcases le_total (endCoord true b x 0) 6 with h | h
  · exact .inl ⟨_, mem_image_of_mem _ ⟨⟨⟨h1.le, h⟩, ⟨hy.1.le, hy.2.le⟩, by rw [h0]; norm_num⟩,
      h0, h3.le⟩, edgeTurn_joinMap_endCoord true b x⟩
  · refine .inr ⟨joinMap true (endCoord true b x), ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩,
      edgeTurn_joinMap_endCoord true b x⟩ <;> simp [joinMap, h0]
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨hy.1.le, hy.2.le⟩
    · linarith [h4]

end Canon.Clasper
