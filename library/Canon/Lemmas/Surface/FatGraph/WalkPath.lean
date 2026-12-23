/-
Paths of edge paths in the space of a fat graph.
-/
import Canon.Lemmas.Surface.FatGraph.Faithful
import Canon.Lemmas.Surface.FatGraph.SpaceHomotopy
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The fundamental groupoid of a fat graph by edge paths

* `Surface.FatGraph.IsWalk.toPath`: an edge path as a path between vertices.
* `Surface.FatGraph.IsWalk.homotopic_toPath_append`: concatenation.
* `Surface.FatGraph.IsWalk.homotopic_map_toPath`: images under maps of graphs.
* `Surface.FatGraph.exists_walk_homotopic`: every path between vertices is one of edge paths.
* `Surface.FatGraph.homotopic_trans_evalAt`: homotopic maps on one path.
-/

noncomputable section

open unitInterval

open scoped Classical

namespace Surface

namespace FatGraph

/-- Two paths which are images of paths with the same ends in a simply connected space are
homotopic. -/
theorem homotopic_of_factor {V X : Type*} [TopologicalSpace V] [TopologicalSpace X]
    [SimplyConnectedSpace V] (f : C(V, X)) {a b : V} (p q : Path a b) {x y : X}
    (p' q' : Path x y) (hp : ∀ t, p' t = f (p t)) (hq : ∀ t, q' t = f (q t)) :
    p'.Homotopic q' := by
  obtain rfl : x = f a := by rw [← p'.source, hp, p.source]
  obtain rfl : y = f b := by rw [← p'.target, hp, p.target]
  rw [show p' = p.map f.continuous from Path.ext (funext hp),
    show q' = q.map f.continuous from Path.ext (funext hq)]
  exact (SimplyConnectedSpace.paths_homotopic p q).map f

/-- Paths with the same points are homotopic. -/
theorem homotopic_of_forall {X : Type*} [TopologicalSpace X] {x y : X} {p q : Path x y}
    (h : ∀ t, p t = q t) : p.Homotopic q :=
  (Path.ext (funext h) : p = q) ▸ Path.Homotopic.refl p

/-- A concatenation of images of paths is the image of the concatenation. -/
theorem trans_factor {V X : Type*} [TopologicalSpace V] [TopologicalSpace X] (f : V → X)
    {a b c : V} {p : Path a b} {q : Path b c} {x y z : X} {p' : Path x y} {q' : Path y z}
    (hp : ∀ t, p' t = f (p t)) (hq : ∀ t, q' t = f (q t)) (t : I) :
    (p'.trans q') t = f ((p.trans q) t) := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs with h
  · exact hp _
  · exact hq _

/-- The images of a path under homotopic maps differ by the tracks of the ends. -/
theorem homotopic_trans_evalAt {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    {f f' : C(A, X)} (H : ContinuousMap.Homotopy f f') {a b : A} (p : Path a b) :
    ((p.map f.continuous).trans (H.evalAt b)).Homotopic
      ((H.evalAt a).trans (p.map f'.continuous)) := by
  let K : C(ℝ × ℝ, X) := ⟨fun x => H (Set.projIcc 0 1 zero_le_one x.1,
    p (Set.projIcc 0 1 zero_le_one x.2)), by fun_prop⟩
  refine homotopic_of_factor K
    ((Path.segment ((0, 0) : ℝ × ℝ) (0, 1)).trans (Path.segment ((0, 1) : ℝ × ℝ) (1, 1)))
    ((Path.segment ((0, 0) : ℝ × ℝ) (1, 0)).trans (Path.segment ((1, 0) : ℝ × ℝ) (1, 1))) _ _
    (fun t => trans_factor _ (fun s => ?_) (fun s => ?_) t)
    (fun t => trans_factor _ (fun s => ?_) (fun s => ?_) t) <;>
  simp [K, Path.segment_apply, AffineMap.lineMap_apply_module, Set.projIcc_of_mem]

variable {G H : FatGraph} {u v w : G.Dart} {l m : List G.Dart}

/-- An edge path as a path between vertices. -/
def IsWalk.toPath (h : G.IsWalk u l v) : Path (Space.mk u 0) (Space.mk v 0) where
  toContinuousMap := h.toMap
  source' := h.toMap_zero
  target' := h.toMap_one

theorem IsWalk.toPath_apply (h : G.IsWalk u l v) (t : I) :
    h.toPath t = G.pathPoint u l (l.length * (t : ℝ)) := rfl

/-- Edge paths which differ by backtracks give homotopic paths. -/
theorem IsWalk.homotopic_toPath (h : G.IsWalk u l v) (h' : G.IsWalk u m v)
    (he : G.PathEquiv l m) : h.toPath.Homotopic h'.toPath :=
  h.homotopicRel_of_pathEquiv h' he

/-- Homotopic edge paths differ by backtracks. -/
theorem IsWalk.pathEquiv_of_homotopic (h : G.IsWalk u l v) (h' : G.IsWalk u m v)
    (he : h.toPath.Homotopic h'.toPath) : G.PathEquiv l m :=
  (h.pathEquiv_iff_homotopicRel h').2 he

/-- The empty edge path stays at its vertex. -/
theorem IsWalk.toPath_nil (h : G.IsWalk u [] v) (t : I) : h.toPath t = Space.mk u 0 :=
  pathPoint_nil u ((([] : List G.Dart).length : ℝ) * (t : ℝ))

/-- The path of a single dart runs along it. -/
theorem toPath_singleton (d : G.Dart) (t : I) :
    (isWalk_singleton d).toPath t = Space.mk d t := by
  rw [IsWalk.toPath_apply, (isWalk_singleton d).pathPoint_cons_of_le (by simpa using t.2.2)]
  simp

/-- An edge path along which the start is replaced by a dart of the same vertex. -/
theorem IsWalk.toPath_congr_start (h : G.IsWalk u l v) (hw : G.SameVertex w u) (t : I) :
    (h.congr_start hw).toPath t = h.toPath t :=
  h.pathPoint_congr hw _

/-- The path of a concatenation is the concatenation of the paths. -/
theorem IsWalk.homotopic_toPath_append (h : G.IsWalk u l v) (h' : G.IsWalk v m w) :
    (h.append h').toPath.Homotopic (h.toPath.trans h'.toPath) := by
  let f : C(ℝ, G.Space) := ⟨G.pathPoint u (l ++ m), continuous_pathPoint (h.append h')⟩
  refine homotopic_of_factor f (Path.segment (0 : ℝ) ((l ++ m).length : ℝ))
    ((Path.segment (0 : ℝ) (l.length : ℝ)).trans
      (Path.segment (l.length : ℝ) ((l ++ m).length : ℝ))) _ _ (fun t => ?_)
    (trans_factor _ (fun t => ?_) fun t => ?_)
  · rw [IsWalk.toPath_apply, Path.segment_apply, AffineMap.lineMap_apply_module]
    simp [f, mul_comm]
  · rw [IsWalk.toPath_apply, Path.segment_apply, AffineMap.lineMap_apply_module]
    simp only [f, ContinuousMap.coe_mk, smul_eq_mul, mul_zero, zero_add]
    rw [h.pathPoint_append_of_le h' (mul_le_of_le_one_left (Nat.cast_nonneg _) t.2.2), mul_comm]
  · rw [IsWalk.toPath_apply, Path.segment_apply, AffineMap.lineMap_apply_module]
    simp only [f, ContinuousMap.coe_mk, smul_eq_mul, List.length_append, Nat.cast_add]
    have h0 : (0 : ℝ) ≤ (m.length : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) t.2.1
    rw [h.pathPoint_append_of_ge h' (by nlinarith)]
    congr 1
    ring

/-- The reversed edge path gives the reversed path. -/
theorem IsWalk.toPath_revWalk (h : G.IsWalk u l v) : h.revWalk.toPath = h.toPath.symm := by
  refine Path.ext (funext fun t => ?_)
  rw [IsWalk.toPath_apply, Path.symm_apply, Function.comp_apply, IsWalk.toPath_apply,
    ← h.pathPoint_revWalk, length_revWalk, coe_symm_eq]
  congr 1
  ring

/-- The map of spaces sends the vertex of a dart to the vertex of its image. -/
theorem WalkMap.IsSpaceMap.map_vertex {g : WalkMap G H} {F : C(G.Space, H.Space)}
    (hF : g.IsSpaceMap F) (d : G.Dart) : F (Space.mk d 0) = Space.mk (g.base d) 0 := by
  rw [hF d 0, WalkMap.spaceFun, Set.Icc.coe_zero, mul_zero]
  exact (g.isWalk d).pathPoint_of_le le_rfl

/-- The map of spaces of a map of graphs sends an edge path to its image. -/
theorem IsWalk.homotopic_map_toPath (h : G.IsWalk u l v) {g : WalkMap G H}
    {F : C(G.Space, H.Space)} (hF : g.IsSpaceMap F) :
    (h.toPath.map F.continuous).Homotopic
      ((g.isWalk_wordImage h).toPath.cast (hF.map_vertex u) (hF.map_vertex v)) := by
  obtain ⟨ρ, hcont, hnn, hzero, hend, hρ⟩ := WalkMap.exists_speed hF h
  set n : ℝ := (l.length : ℝ)
  set n' : ℝ := ((g.wordImage l).length : ℝ)
  let f : C(ℝ, H.Space) :=
    ⟨H.pathPoint (g.base u) (g.wordImage l), continuous_pathPoint (g.isWalk_wordImage h)⟩
  let p : Path (0 : ℝ) n' :=
    { toFun := fun t => ρ (n * t)
      continuous_toFun := hcont.comp (by fun_prop)
      source' := by simp [hzero]
      target' := by simp [n, n', hend] }
  refine homotopic_of_factor f p (Path.segment 0 n') _ _ (fun t => ?_) fun t => ?_
  · exact hρ _ (mul_nonneg (Nat.cast_nonneg _) t.2.1)
  · rw [Path.cast_coe, IsWalk.toPath_apply, Path.segment_apply, AffineMap.lineMap_apply_module]
    simp [f, n', mul_comm]

/-! ### Every path between vertices is one of edge paths -/

/-- Multiplication on the unit interval is continuous. -/
theorem continuous_mul_unitInterval : Continuous fun p : I × I => p.1 * p.2 :=
  Continuous.subtype_mk (f := fun p : I × I => (p.1 : ℝ) * p.2) (by fun_prop) _

/-- The path along a dart from its tail to a point of it. -/
def edgePath (d : G.Dart) (t : I) : Path (Space.mk d 0) (Space.mk d t) where
  toFun s := Space.mk d (t * s)
  continuous_toFun := continuous_quot_mk.comp
    (continuous_const.prodMk
      (continuous_mul_unitInterval.comp (continuous_const.prodMk continuous_id)))
  source' := by simp
  target' := by simp

/-- The radial path to a point from the nearest vertex; it stays at a middle of an edge. -/
def rayFun (G : FatGraph) : G.Space → C(I, G.Space) :=
  Quot.lift (fun p =>
    if (p.2 : ℝ) < 1 / 2 then (edgePath p.1 p.2).toContinuousMap
    else if 1 / 2 < (p.2 : ℝ) then (edgePath (G.τ p.1) (σ p.2)).toContinuousMap
    else ContinuousMap.const I (Space.mk p.1 p.2)) <| by
  rintro _ _ (⟨d, t⟩ | ⟨d⟩)
  · dsimp only
    have e := coe_symm_eq t
    rcases lt_trichotomy (t : ℝ) (1 / 2) with h | h | h
    · rw [if_pos h, if_neg (by linarith), if_pos (by linarith), G.τ_τ, symm_symm]
    · rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
        if_neg (by linarith), mk_τ]
    · rw [if_neg (by linarith), if_pos h, if_pos (by linarith)]
  · simp only [Set.Icc.coe_zero, one_half_pos, if_true]
    refine ContinuousMap.ext fun s => ?_
    show Space.mk d (0 * s) = Space.mk (G.σ d) (0 * s)
    rw [zero_mul]
    exact (sameVertex_σ d).mk_zero_eq

/-- The radial paths vary continuously on a star. -/
theorem continuousOn_rayFun (a : G.Dart) : ContinuousOn G.rayFun (Cover.star a) := by
  refine (Topology.IsQuotientMap.continuousOn_isOpen_iff (f := Quot.mk G.Glue)
    isQuotientMap_quot_mk (Cover.isOpen_star a)).2 ?_
  rintro ⟨d, t⟩ hz
  let g₁ : C(G.Dart × I, C(I, G.Space)) := ContinuousMap.curry
    ⟨fun p => Space.mk p.1.1 (p.1.2 * p.2), continuous_quot_mk.comp
      ((continuous_fst.comp continuous_fst).prodMk
        (continuous_mul_unitInterval.comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))⟩
  let g₂ : C(G.Dart × I, C(I, G.Space)) := ContinuousMap.curry
    ⟨fun p => Space.mk (G.τ p.1.1) (σ p.1.2 * p.2), continuous_quot_mk.comp
      ((continuous_of_discreteTopology.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_mul_unitInterval.comp
          ((continuous_symm.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)))⟩
  refine ContinuousAt.continuousWithinAt ?_
  have hc : Continuous fun p : G.Dart × I => (p.2 : ℝ) := by fun_prop
  rcases Cover.mk_mem_star.1 hz with ⟨-, h⟩ | ⟨-, h⟩
  · refine g₁.continuous.continuousAt.congr ?_
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with p hp
    refine ContinuousMap.ext fun s => ?_
    have hp' : (p.2 : ℝ) < 1 / 2 := hp
    show g₁ p s = (if (p.2 : ℝ) < 1 / 2 then _ else _ : C(I, G.Space)) s
    rw [if_pos hp']
    rfl
  · refine g₂.continuous.continuousAt.congr ?_
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with p hp
    have hp' : 1 / 2 < (p.2 : ℝ) := hp
    refine ContinuousMap.ext fun s => ?_
    show g₂ p s = (if (p.2 : ℝ) < 1 / 2 then _
      else if 1 / 2 < (p.2 : ℝ) then _ else _ : C(I, G.Space)) s
    rw [if_neg hp'.not_gt, if_pos hp']
    rfl

/-- A family of rays carries the ray of the start of a path to the ray of its end. -/
theorem homotopic_ray_trans {X : Type*} [TopologicalSpace X] {U : Set X} {Ψ : X → C(I, X)}
    (hΨ : ContinuousOn Ψ U) {c : X} (h0 : ∀ z ∈ U, Ψ z 0 = c) (h1 : ∀ z ∈ U, Ψ z 1 = z)
    {z z' : X} (q : Path z z') (hq : ∀ t, q t ∈ U) (p : Path c z) (p' : Path c z')
    (hp : ∀ s, p s = Ψ z s) (hp' : ∀ s, p' s = Ψ z' s) : (p.trans q).Homotopic p' := by
  let Φ : C(I, C(I, X)) :=
    ⟨fun t => Ψ (q t), hΨ.comp_continuous q.continuous hq⟩
  let K : C(ℝ × ℝ, X) := ⟨fun x => Φ.uncurry (Set.projIcc 0 1 zero_le_one x.1,
    Set.projIcc 0 1 zero_le_one x.2), by fun_prop⟩
  refine Path.Homotopic.trans ?_ (Nonempty.intro (Path.Homotopy.reflTrans p'))
  refine homotopic_of_factor K
    ((Path.segment ((0, 0) : ℝ × ℝ) (0, 1)).trans (Path.segment ((0, 1) : ℝ × ℝ) (1, 1)))
    ((Path.segment ((0, 0) : ℝ × ℝ) (1, 0)).trans (Path.segment ((1, 0) : ℝ × ℝ) (1, 1))) _ _
    (fun t => trans_factor _ (fun s => ?_) (fun s => ?_) t)
    (fun t => trans_factor _ (fun s => ?_) (fun s => ?_) t) <;>
  simp [K, Φ, Path.segment_apply, AffineMap.lineMap_apply_module, Set.projIcc_of_mem,
    hp, hp', h0 _ (hq _), h1 _ (hq _)]

/-- The path runs along an edge path and then along the dart up to the parameter. -/
def IsWalkEdge {z : G.Space} (p : Path (Space.mk u 0) z) (a : G.Dart × I) : Prop :=
  ∃ (hz : Space.mk a.1 a.2 = z) (l : List G.Dart) (h : G.IsWalk u l a.1),
    p.Homotopic ((h.toPath.trans (edgePath a.1 a.2)).cast rfl hz.symm)

/-- The condition does not depend on the representative of the point. -/
theorem isWalkEdge_iff {z : G.Space} (p : Path (Space.mk u 0) z) {a b : G.Dart × I}
    (hab : Space.mk a.1 a.2 = Space.mk b.1 b.2) : IsWalkEdge p a ↔ IsWalkEdge p b := by
  suffices hrev : ∀ d t, IsWalkEdge p (d, t) → IsWalkEdge p (G.τ d, σ t) by
    have main : ∀ x y, Relation.EqvGen G.Glue x y → (IsWalkEdge p x ↔ IsWalkEdge p y) := by
      intro x y hxy
      induction hxy with
      | rel x y h =>
        rcases h with ⟨d, t⟩ | ⟨d⟩
        · exact ⟨hrev d t, fun h => by simpa [G.τ_τ] using hrev _ _ h⟩
        · constructor
          · rintro ⟨hz, l, h, hp⟩
            refine ⟨(sameVertex_σ d).mk_zero_eq.symm.trans hz, l,
              h.congr_end (sameVertex_σ d), ?_⟩
            refine hp.trans (homotopic_of_forall fun t => ?_)
            simp only [Path.cast_coe, Path.trans_apply]
            split_ifs
            · rfl
            · refine (congrArg (Space.mk _) (zero_mul _)).trans (Eq.trans ?_
                (congrArg (Space.mk _) (zero_mul _)).symm)
              exact (sameVertex_σ d).mk_zero_eq
          · rintro ⟨hz, l, h, hp⟩
            refine ⟨(sameVertex_σ d).mk_zero_eq.trans hz, l,
              h.congr_end (sameVertex_σ d).symm, ?_⟩
            refine hp.trans (homotopic_of_forall fun t => ?_)
            simp only [Path.cast_coe, Path.trans_apply]
            split_ifs
            · rfl
            · refine (congrArg (Space.mk _) (zero_mul _)).trans (Eq.trans ?_
                (congrArg (Space.mk _) (zero_mul _)).symm)
              exact (sameVertex_σ d).mk_zero_eq.symm
      | refl x => rfl
      | symm x y h ih => exact ih.symm
      | trans x y z h h' ih ih' => exact ih.trans ih'
    exact main a b (Quot.eqvGen_exact hab)
  rintro d t ⟨rfl, l, h, hp⟩
  refine ⟨(mk_τ d t), l ++ [d], h.append (isWalk_singleton d), hp.trans ?_⟩
  let f : C(ℝ, G.Space) := ⟨fun x => Space.mk d (Set.projIcc 0 1 zero_le_one x),
    continuous_quot_mk.comp (continuous_const.prodMk continuous_projIcc)⟩
  have hedge : (edgePath d t).Homotopic (((isWalk_singleton d).toPath.trans
      (edgePath (G.τ d) (σ t))).cast rfl (mk_τ d t).symm) := by
    refine homotopic_of_factor f (Path.segment 0 (t : ℝ))
      ((Path.segment (0 : ℝ) 1).trans (Path.segment 1 (t : ℝ))) _ _ (fun s => ?_) fun s => ?_
    · show Space.mk d (t * s) = Space.mk d (Set.projIcc 0 1 zero_le_one _)
      rw [Path.segment_apply, AffineMap.lineMap_apply_module]
      simp only [smul_eq_mul, mul_zero, zero_add]
      rw [Set.projIcc_of_mem zero_le_one
        ⟨mul_nonneg s.2.1 t.2.1, mul_le_one₀ s.2.2 t.2.1 t.2.2⟩]
      exact congrArg (Space.mk d) (Subtype.ext (mul_comm _ _))
    · rw [Path.cast_coe]
      refine trans_factor _ (fun r => ?_) (fun r => ?_) s
      · rw [toPath_singleton]
        show _ = Space.mk d (Set.projIcc 0 1 zero_le_one _)
        rw [Path.segment_apply, AffineMap.lineMap_apply_module]
        simp
      · show Space.mk (G.τ d) (σ t * r) = _
        rw [← mk_τ (G.τ d), G.τ_τ]
        simp only [f, Path.segment_apply,
          AffineMap.lineMap_apply_module, smul_eq_mul]
        refine congrArg (Space.mk d) (Subtype.ext ?_)
        have h1 := mul_le_one₀ (a := 1 - (t : ℝ)) (by linarith [t.2.1]) r.2.1 r.2.2
        have h2 := mul_nonneg (a := 1 - (t : ℝ)) (by linarith [t.2.2]) r.2.1
        rw [Set.projIcc_of_mem zero_le_one ⟨by nlinarith, by nlinarith⟩, coe_symm_eq]
        simp only [Set.Icc.coe_mul, coe_symm_eq]
        ring
  have key : ∀ {z : G.Space} (hz : z = Space.mk d t) (hz' : z = Space.mk (G.τ d) (σ t)),
      (h.toPath.trans (edgePath d t)).Homotopic
        (((h.append (isWalk_singleton d)).toPath.trans (edgePath (G.τ d) (σ t))).cast rfl
          (hz.symm.trans hz')) := by
    intro z hz hz'
    refine ((Path.Homotopic.refl _).hcomp hedge).trans ?_
    refine Path.Homotopic.trans ?_ (Path.Homotopic.pathCast
      (((h.homotopic_toPath_append (isWalk_singleton d)).symm).hcomp (Path.Homotopic.refl _)) _ _)
    refine Path.Homotopic.trans ?_ (Path.Homotopic.pathCast
      (Nonempty.intro (Path.Homotopy.transAssoc _ _ _).symm) _ _)
    exact homotopic_of_forall fun s => by simp only [Path.cast_coe, Path.trans_apply]
  exact key rfl (mk_τ d t).symm

/-- The path along a dart from its tail, as a function of the points of its edge. -/
def edgeRay (G : FatGraph) (a : G.Dart) : G.Space → C(I, G.Space) :=
  Quot.lift (fun p =>
    if p.2 = 0 ∨ p.2 = 1 then ContinuousMap.const I (Space.mk a 0)
    else if p.1 = a then (edgePath a p.2).toContinuousMap
    else if p.1 = G.τ a then (edgePath a (σ p.2)).toContinuousMap
    else ContinuousMap.const I (Space.mk a 0)) <| by
  rintro _ _ (⟨d, t⟩ | ⟨d⟩)
  · by_cases ht : t = 0 ∨ t = 1
    · rw [if_pos ht, if_pos (show σ t = 0 ∨ σ t = 1 by simpa [or_comm] using ht)]
    · rw [if_neg ht, if_neg (show ¬(σ t = 0 ∨ σ t = 1) by simpa [or_comm] using ht)]
      by_cases h₁ : d = a
      · subst h₁
        simp only [G.τ_ne, if_true, if_false]
        exact congrArg (fun r => (edgePath d r).toContinuousMap) (symm_symm t).symm
      · by_cases h₂ : d = G.τ a
        · subst h₂
          simp [G.τ_τ, G.τ_ne]
        · have h₃ : G.τ d ≠ a := fun h => h₂ (by rw [← h, G.τ_τ])
          have h₄ : G.τ d ≠ G.τ a := fun h => h₁ (by simpa [G.τ_τ] using congrArg G.τ h)
          simp [h₁, h₂, h₃, h₄]
  · simp

/-- The paths along a dart vary continuously on its edge. -/
theorem continuousOn_edgeRay (a : G.Dart) : ContinuousOn (G.edgeRay a) (Cover.edge a) := by
  refine (Topology.IsQuotientMap.continuousOn_isOpen_iff (f := Quot.mk G.Glue)
    isQuotientMap_quot_mk (Cover.isOpen_edge a)).2 ?_
  rintro ⟨d, t⟩ hz
  let g₁ : C(G.Dart × I, C(I, G.Space)) := ContinuousMap.curry
    ⟨fun p => Space.mk a ((if p.1.1 = a then p.1.2 else σ p.1.2) * p.2),
      continuous_quot_mk.comp (continuous_const.prodMk (continuous_mul_unitInterval.comp
        (((continuous_prod_of_discrete_left.2 fun d => by
          by_cases h : d = a
          · simpa [h] using continuous_id'
          · simpa [h] using continuous_symm :
            Continuous fun p : G.Dart × I => if p.1 = a then p.2 else σ p.2).comp
          continuous_fst).prodMk continuous_snd)))⟩
  refine g₁.continuous.continuousWithinAt.congr (fun p hp => ?_) ?_
  · obtain ⟨h, hne⟩ := Cover.mk_mem_edge.1 hp
    refine ContinuousMap.ext fun s => ?_
    show (if p.2 = 0 ∨ p.2 = 1 then _ else if p.1 = a then _ else if p.1 = G.τ a then _ else _ :
      C(I, G.Space)) s = Space.mk a ((if p.1 = a then p.2 else σ p.2) * s)
    rw [if_neg hne]
    rcases h with h | h
    · rw [if_pos h, if_pos h]
      rfl
    · have h' : p.1 ≠ a := fun e => G.τ_ne a (h.symm.trans e)
      rw [if_neg h', if_pos h, if_neg h']
      rfl
  · obtain ⟨h, hne⟩ := Cover.mk_mem_edge.1 hz
    refine ContinuousMap.ext fun s => ?_
    show (if t = 0 ∨ t = 1 then _ else if d = a then _ else if d = G.τ a then _ else _ :
      C(I, G.Space)) s = Space.mk a ((if d = a then t else σ t) * s)
    rw [if_neg hne]
    rcases h with h | h
    · rw [if_pos h, if_pos h]
      rfl
    · have h' : d ≠ a := fun e => G.τ_ne a (h.symm.trans e)
      rw [if_neg h', if_pos h, if_neg h']
      rfl

/-- Edge path and dart are carried along a path in a set with rays from a vertex. -/
theorem IsWalkEdge.of_rays {U : Set G.Space} {Ψ : G.Space → C(I, G.Space)}
    (hΨ : ContinuousOn Ψ U) {a : G.Dart}
    (hray : ∀ z ∈ U, ∃ d t, Space.mk d t = z ∧ G.SameVertex a d ∧
      ∀ s, Ψ z s = Space.mk d (t * s))
    {z z' : G.Space} {p : Path (Space.mk u 0) z} {p' : Path (Space.mk u 0) z'} (q : Path z z')
    (hq : ∀ t, q t ∈ U) (hpq : p'.Homotopic (p.trans q)) {x : G.Dart × I}
    (hx : IsWalkEdge p x) : ∃ y, IsWalkEdge p' y := by
  obtain ⟨d, t, rfl, had, hd⟩ := hray z (q.source ▸ hq 0)
  obtain ⟨d', t', rfl, had', hd'⟩ := hray z' (q.target ▸ hq 1)
  obtain ⟨hxz, -⟩ := id hx
  obtain ⟨hz', l, h, hp⟩ := (isWalkEdge_iff p (b := (d, t)) hxz).1 hx
  refine ⟨(d', t'), rfl, l, h.congr_end (had.symm.trans had'), hpq.trans ?_⟩
  have h0 : ∀ z ∈ U, Ψ z 0 = Space.mk a 0 := fun z hz => by
    obtain ⟨e, r, -, hae, he⟩ := hray z hz
    rw [he, mul_zero]
    exact hae.mk_zero_eq.symm
  have h1 : ∀ z ∈ U, Ψ z 1 = z := fun z hz => by
    obtain ⟨e, r, her, -, he⟩ := hray z hz
    rw [he, mul_one, her]
  have key : ((edgePath d t).cast had.mk_zero_eq rfl).trans q |>.Homotopic
      ((edgePath d' t').cast had'.mk_zero_eq rfl) :=
    homotopic_ray_trans hΨ h0 h1 q hq _ _ (fun s => (hd s).symm) fun s => (hd' s).symm
  let L : Path (Space.mk u 0) (Space.mk a 0) := h.toPath.cast rfl had.mk_zero_eq
  refine Path.Homotopic.trans
    (p₁ := (L.trans ((edgePath d t).cast had.mk_zero_eq rfl)).trans q) ?_ ?_
  · refine (hp.trans (homotopic_of_forall fun s => ?_)).hcomp (Path.Homotopic.refl q)
    simp only [L, Path.cast_coe, Path.trans_apply]
  · refine Path.Homotopic.trans (Nonempty.intro (Path.Homotopy.transAssoc _ _ _)) ?_
    refine ((Path.Homotopic.refl L).hcomp key).trans (homotopic_of_forall fun s => ?_)
    simp only [L, Path.cast_coe, Path.trans_apply]
    rfl

/-- Every path between vertices is homotopic to the path of an edge path. -/
theorem exists_walk_homotopic (γ : Path (Space.mk u 0) (Space.mk v 0)) :
    ∃ (l : List G.Dart) (h : G.IsWalk u l v), γ.Homotopic h.toPath := by
  let pre : ∀ x : I, Path (Space.mk u 0) (γ x) := fun x =>
    { toFun := fun s => γ (x * s)
      continuous_toFun := γ.continuous.comp
        (continuous_mul_unitInterval.comp (continuous_const.prodMk continuous_id))
      source' := by simp
      target' := by simp }
  let good : Set I := {x | ∃ a, IsWalkEdge (pre x) a}
  have step : ∀ x y : I, ∀ U : Set G.Space,
      (∃ (a : G.Dart) (Ψ : G.Space → C(I, G.Space)), ContinuousOn Ψ U ∧
        ∀ z ∈ U, ∃ d t, Space.mk d t = z ∧ G.SameVertex a d ∧ ∀ s, Ψ z s = Space.mk d (t * s)) →
      (∀ r ∈ Set.uIcc x y, γ r ∈ U) → x ∈ good → y ∈ good := by
    rintro x y U ⟨a, Ψ, hΨ, hray⟩ hU ⟨e, he⟩
    let ρ : C(ℝ, G.Space) := ⟨γ.extend, γ.continuous_extend⟩
    let q : Path (γ x) (γ y) :=
      { toFun := fun s => γ.extend ((Path.segment (x : ℝ) (y : ℝ)) s)
        continuous_toFun := γ.continuous_extend.comp (Path.continuous _)
        source' := by simp
        target' := by simp }
    have hmem : ∀ s, (Path.segment (x : ℝ) (y : ℝ)) s ∈ Set.uIcc (x : ℝ) (y : ℝ) := fun s => by
      rw [Path.segment_apply, ← segment_eq_uIcc, segment_eq_image_lineMap]
      exact ⟨s, s.2, rfl⟩
    have hI : ∀ r ∈ Set.uIcc (x : ℝ) (y : ℝ), r ∈ Set.Icc (0 : ℝ) 1 := fun r hr =>
      Set.uIcc_subset_Icc x.2 y.2 hr
    refine he.of_rays hΨ hray q (fun s => ?_) ?_
    · have hr := hmem s
      show γ.extend _ ∈ U
      rw [γ.extend_apply (hI _ hr)]
      exact hU _ (by rcases Set.mem_uIcc.1 hr with h | h <;> [exact Set.mem_uIcc.2 (.inl h);
        exact Set.mem_uIcc.2 (.inr h)])
    · refine homotopic_of_factor ρ (Path.segment 0 (y : ℝ))
        ((Path.segment 0 (x : ℝ)).trans (Path.segment (x : ℝ) (y : ℝ))) _ _ (fun s => ?_)
        (trans_factor _ (fun s => ?_) fun s => rfl)
      · show γ _ = γ.extend _
        rw [Path.segment_apply, AffineMap.lineMap_apply_module]
        simp only [smul_eq_mul, mul_zero, zero_add]
        rw [γ.extend_apply ⟨mul_nonneg s.2.1 y.2.1, mul_le_one₀ s.2.2 y.2.1 y.2.2⟩]
        exact congrArg γ (Subtype.ext (mul_comm _ _))
      · show γ _ = γ.extend _
        rw [Path.segment_apply, AffineMap.lineMap_apply_module]
        simp only [smul_eq_mul, mul_zero, zero_add]
        rw [γ.extend_apply ⟨mul_nonneg s.2.1 x.2.1, mul_le_one₀ s.2.2 x.2.1 x.2.2⟩]
        exact congrArg γ (Subtype.ext (mul_comm _ _))
  have hloc : IsLocallyConstant fun x => x ∈ good := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    obtain ⟨U, hU, hxU, hUray⟩ : ∃ U, IsOpen U ∧ γ x ∈ U ∧
        ∃ (a : G.Dart) (Ψ : G.Space → C(I, G.Space)), ContinuousOn Ψ U ∧
          ∀ z ∈ U, ∃ d t, Space.mk d t = z ∧ G.SameVertex a d ∧
            ∀ s, Ψ z s = Space.mk d (t * s) := by
      obtain ⟨⟨d, t⟩, hdt⟩ := Quot.exists_rep (γ x)
      change Space.mk d t = γ x at hdt
      have hstar : ∀ a, ∀ z ∈ Cover.star a, ∃ d t, Space.mk d t = z ∧ G.SameVertex a d ∧
          ∀ s, G.rayFun z s = Space.mk d (t * s) := by
        intro a z hz
        induction z using Quot.ind with
        | mk p =>
          obtain ⟨e, r⟩ := p
          rcases Cover.mk_mem_star.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine ⟨e, r, rfl, h1, fun s => ?_⟩
            show (if (r : ℝ) < 1 / 2 then _ else _ : C(I, G.Space)) s = _
            rw [if_pos h2]
            rfl
          · refine ⟨G.τ e, σ r, mk_τ e r, h1, fun s => ?_⟩
            have h2' : 1 / 2 < (r : ℝ) := h2
            show (if (r : ℝ) < 1 / 2 then _ else if 1 / 2 < (r : ℝ) then _ else _ :
              C(I, G.Space)) s = _
            rw [if_neg h2'.not_gt, if_pos h2']
            rfl
      rcases lt_trichotomy (t : ℝ) (1 / 2) with ht | ht | ht
      · exact ⟨_, Cover.isOpen_star d, hdt ▸ Cover.mk_mem_star.2 (.inl ⟨.refl _ d, ht⟩), d,
          G.rayFun, continuousOn_rayFun d, hstar d⟩
      · refine ⟨_, Cover.isOpen_edge d, hdt ▸ Cover.mk_mem_edge.2 ⟨.inl rfl, ?_⟩, d,
          G.edgeRay d, continuousOn_edgeRay d, ?_⟩
        · rintro (rfl | rfl) <;> norm_num at ht
        · intro z hz
          induction z using Quot.ind with
          | mk p =>
            obtain ⟨e, r⟩ := p
            obtain ⟨h, hne⟩ := Cover.mk_mem_edge.1 hz
            have hne' : ¬(r = 0 ∨ r = 1) := hne
            rcases h with h | h
            · change e = d at h
              subst h
              refine ⟨e, r, rfl, .refl _ e, fun s => ?_⟩
              show (if r = 0 ∨ r = 1 then _ else if e = e then _ else _ : C(I, G.Space)) s = _
              rw [if_neg hne', if_pos rfl]
              rfl
            · change e = G.τ d at h
              subst h
              refine ⟨d, σ r, ?_, .refl _ d, fun s => ?_⟩
              · have := mk_τ (G.τ d) r
                rwa [G.τ_τ] at this
              · show (if r = 0 ∨ r = 1 then _ else if G.τ d = d then _ else
                  if G.τ d = G.τ d then _ else _ : C(I, G.Space)) s = _
                rw [if_neg hne', if_neg (G.τ_ne d), if_pos rfl]
                rfl
      · exact ⟨_, Cover.isOpen_star (G.τ d),
          hdt ▸ Cover.mk_mem_star.2 (.inr ⟨.refl _ _, ht⟩), G.τ d, G.rayFun,
          continuousOn_rayFun _, hstar _⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (γ.continuous.continuousAt (hU.mem_nhds hxU))
    filter_upwards [Metric.ball_mem_nhds x hε] with y hy
    have hsub : ∀ r ∈ Set.uIcc x y, γ r ∈ U := fun r hr => by
      refine hball (Metric.mem_ball.2 (lt_of_le_of_lt ?_ (Metric.mem_ball.1 hy)))
      rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
      refine Set.abs_sub_left_of_mem_uIcc ?_
      rcases Set.mem_uIcc.1 hr with h | h
      exacts [Set.mem_uIcc.2 (.inl h), Set.mem_uIcc.2 (.inr h)]
    exact propext ⟨fun h => step y x U hUray (Set.uIcc_comm x y ▸ hsub) h,
      fun h => step x y U hUray hsub h⟩
  have h0 : (0 : I) ∈ good := by
    refine ⟨(u, 0), γ.source.symm, [], isWalk_refl u, homotopic_of_forall fun s => ?_⟩
    show γ (0 * s) = _
    simp only [Path.cast_coe, Path.trans_apply]
    rw [zero_mul, γ.source]
    split_ifs
    · exact (IsWalk.toPath_nil _ _).symm
    · exact (congrArg (Space.mk u) (zero_mul _)).symm
  obtain ⟨e, he⟩ : (1 : I) ∈ good := (hloc.apply_eq_of_isPreconnected isPreconnected_univ
    (Set.mem_univ (0 : I)) (Set.mem_univ (1 : I))).mp h0
  obtain ⟨hz, -⟩ := id he
  obtain ⟨hz', l, h, hp⟩ := (isWalkEdge_iff (pre 1) (b := (v, 0)) (hz.trans γ.target)).1 he
  refine ⟨l, h, ?_⟩
  have h1 : γ.Homotopic ((pre 1).cast rfl γ.target.symm) :=
    homotopic_of_forall fun s => congrArg γ (one_mul s).symm
  refine (h1.trans (Path.Homotopic.pathCast hp rfl γ.target.symm)).trans ?_
  refine Path.Homotopic.trans ?_ (Nonempty.intro (Path.Homotopy.transRefl h.toPath))
  refine homotopic_of_forall fun s => ?_
  simp only [Path.cast_coe, Path.trans_apply]
  split_ifs
  · rfl
  · exact congrArg (Space.mk v) (zero_mul _)

end FatGraph

end Surface

end
