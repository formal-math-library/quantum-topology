/-
The link of a vertex of a quasi-regular triangulation of a 3-manifold is a sphere.
-/
import Canon.Lemmas.SpineCalculus.QuasiRegular.LinkWeights
import Canon.Lemmas.SpineCalculus.QuasiRegular.Potential
import Canon.Lemmas.SpineCalculus.Sweep.EulerTwo
import Canon.Lemmas.SpineCalculus.Sweep.Sphere
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Vertex links are spheres

A chart round a vertex meets every edge and face there in points close to the vertex. A function
on the faces with sum zero round every tetrahedron is a cocycle on the chart without the vertex,
which is simply connected, so it is a coboundary on the link; hence the link is a sphere by its
count.

## Main definitions

* `SpineCalculus.vertexSphere`: the link of a vertex as a `SpineCalculus.LinkSphere`.

## Main results

* `SpineCalculus.exists_starPotential`: cocycles on the link are coboundaries.
-/

open TuraevViro TuraevViro.GluedTetrahedra Finset Topology Filter
open scoped unitInterval

noncomputable section

namespace SpineCalculus

/-- Two corners of a tetrahedron leave two others. -/
theorem exists_others : ∀ a i : Fin 4, a ≠ i → ∃ b b', a ≠ b ∧ a ≠ b' ∧ b ≠ b' ∧ i ≠ b ∧ i ≠ b' ∧
    ∀ d, d ≠ i → d = a ∨ d = b ∨ d = b' := by
  decide

open scoped Classical

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- Coordinates near the corner `a`: `1 - ε` there and the rest split between `b` and `b'`, all of
it at `b` at the beginning and half of it at the end. -/
def nearCoords (ε : ℝ) (r : I) (a b b' : Fin 4) : Fin 4 → ℝ :=
  Pi.single a (1 - ε) + Pi.single b (ε * (1 - (r : ℝ) / 2)) + Pi.single b' (ε * ((r : ℝ) / 2))

/-- They are coordinates of a point of the tetrahedron. -/
theorem nearCoords_mem {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) (r : I) (a b b' : Fin 4) :
    nearCoords ε r a b b' ∈ stdSimplex ℝ (Fin 4) := by
  have hr := r.2
  refine ⟨fun c => ?_, ?_⟩
  · simp only [nearCoords, Pi.add_apply, Pi.single_apply]
    split_ifs <;> nlinarith [hε.1, hε.2, hr.1, hr.2]
  · simp only [nearCoords, Pi.add_apply, sum_add_distrib, sum_pi_single']
    simp
    ring

/-- The point of a tetrahedron with these coordinates. -/
def nearPoint {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) (r : I) (a b b' : Fin 4) :
    stdSimplex ℝ (Fin 4) :=
  ⟨nearCoords ε r a b b', nearCoords_mem hε r a b b'⟩

/-- The coordinates of that point. -/
theorem nearPoint_apply {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) (r : I) (a b b' d : Fin 4) :
    (nearPoint hε r a b b' : Fin 4 → ℝ) d = (if d = a then 1 - ε else 0) +
      (if d = b then ε * (1 - (r : ℝ) / 2) else 0) + if d = b' then ε * ((r : ℝ) / 2) else 0 := by
  show nearCoords ε r a b b' d = _
  simp [nearCoords, Pi.single_apply]

variable (hT : T.IsQuasiRegular) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)

/-- The point near a vertex on an edge does not depend on the tetrahedron. -/
theorem tetMap_nearPoint_eq {t u : T.Tet} {a b a' b' : Fin 4} (hab : a ≠ b) (hab' : a' ≠ b')
    (h : cornerPoint hT t a = cornerPoint hT u a') (he : edgeOf T t a b = edgeOf T u a' b') :
    tetMap hT t (nearPoint hε 0 a b b) = tetMap hT u (nearPoint hε 0 a' b' b') := by
  let S : T.Tet × TetEdge → Prop := fun z => ∀ c d, c ≠ d → z.2.1 = {c, d} →
    cornerPoint hT z.1 c = cornerPoint hT t a →
      tetMap hT z.1 (nearPoint hε 0 c d d) = tetMap hT t (nearPoint hε 0 a b b)
  have hS : ∀ x y, T.EdgeStep x y → (S x ↔ S y) := by
    rintro ⟨t₁, s⟩ ⟨t₂, s'⟩ ⟨g, h₁, hns, h₂, hs'⟩
    dsimp only at h₁ hns h₂ hs'
    subst h₁ h₂
    have key : ∀ c d, s.1 = {c, d} →
        cornerPoint hT (T.side (g, true)).1 (T.perm g c) =
            cornerPoint hT (T.side (g, false)).1 c ∧
          tetMap hT (T.side (g, true)).1 (nearPoint hε 0 (T.perm g c) (T.perm g d) (T.perm g d)) =
            tetMap hT (T.side (g, false)).1 (nearPoint hε 0 c d d) := fun c d hcd => by
      have hc : c ≠ (T.side (g, false)).2 := ne_of_mem_of_not_mem (by rw [hcd]; simp) hns
      have hd : d ≠ (T.side (g, false)).2 := ne_of_mem_of_not_mem (by rw [hcd]; simp) hns
      refine ⟨cornerPoint_perm hT g hc, tetMap_perm hT g ?_ ?_⟩
      · simp [nearPoint_apply, hc.symm, hd.symm]
      · funext l
        simp [nearPoint_apply, Equiv.symm_apply_eq]
    constructor
    · intro hx c d hcd hs hc
      obtain ⟨c, rfl⟩ := (T.perm g).surjective c
      obtain ⟨d, rfl⟩ := (T.perm g).surjective d
      have hs₁ : s.1 = {c, d} := (Finset.image_injective (T.perm g).injective)
        (by rw [← hs', hs]; simp)
      obtain ⟨k₁, k₂⟩ := key c d hs₁
      exact k₂.trans (hx c d (fun h => hcd (congrArg _ h)) hs₁ (k₁.symm.trans hc))
    · intro hy c d hcd hs hc
      obtain ⟨k₁, k₂⟩ := key c d hs
      exact k₂.symm.trans (hy _ _ ((T.perm g).injective.ne hcd) (by rw [hs', hs]; simp)
        (k₁.trans hc))
  have hbase : S (t, ⟨{a, b}, card_pair hab⟩) := fun c d hcd hs hc => by
    obtain rfl := cornerPoint_injective hT t hc
    have hd : d = b := by
      have : d ∈ ({c, b} : Finset (Fin 4)) := (show ({c, b} : Finset (Fin 4)) = {c, d} from hs) ▸
        by simp
      simpa [hcd.symm] using this
    rw [hd]
  rw [edgeOf_eq hab, edgeOf_eq hab'] at he
  exact (((QuotInvariant.iff_of_mk_eq hS he).1 hbase) a' b' hab' rfl h.symm).symm

variable [T2Space M]

omit [T2Space M] in
/-- A point with weight one at a vertex is that vertex. -/
theorem eq_cornerPoint_of_pointWeight_eq_one {p q : M} (h : pointWeight hT q p = 1) : q = p := by
  obtain ⟨t, x, rfl⟩ := exists_tetMap_eq hT q
  obtain ⟨a, rfl⟩ : ∃ a, cornerPoint hT t a = p := by
    by_contra hp
    rw [pointWeight_tetMap_of_ne hT (fun a e => hp ⟨a, e⟩)] at h
    exact zero_ne_one h
  rw [pointWeight_tetMap_cornerPoint] at h
  refine congrArg (tetMap hT t) (stdSimplex.ext (funext fun b => ?_))
  rcases eq_or_ne b a with rfl | hb
  · exact h.trans (Pi.single_eq_same (M := fun _ => ℝ) b 1).symm
  · have hs := (sum_erase_add univ (fun b => (x : Fin 4 → ℝ) b) (mem_univ a)).trans
      (stdSimplex.sum_eq_one x)
    rw [h, add_eq_right] at hs
    rw [(sum_eq_zero_iff_of_nonneg fun c _ => stdSimplex.zero_le x c).1 hs b (by simp [hb])]
    exact (Pi.single_eq_of_ne (M := fun _ => ℝ) hb 1).symm

/-- The points of weight near one at a vertex are near it. -/
theorem exists_weight_bound {p : M} {N : Set M} (hN : IsOpen N) (hp : p ∈ N) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ q, 1 - ε ≤ pointWeight hT q p → q ∈ N := by
  have : CompactSpace (GluedSpace T.side T.perm T.ideal) := compactSpace_gluedSpace _ _ _
  have : CompactSpace M := T.homeo.compactSpace
  have hlt : ∀ q ∈ Nᶜ, pointWeight hT q p < 1 := fun q hq =>
    (pointWeight_mem_Icc hT q p).2.lt_of_ne fun h =>
      hq (eq_cornerPoint_of_pointWeight_eq_one hT h ▸ hp)
  obtain ⟨m, hm, hbound⟩ : ∃ m ∈ Set.Ico (0 : ℝ) 1, ∀ q ∈ Nᶜ, pointWeight hT q p ≤ m := by
    rcases (Nᶜ).eq_empty_or_nonempty with h | h
    · exact ⟨0, by simp, fun q hq => absurd hq (by simp [h])⟩
    · obtain ⟨q₀, hq₀, hmax⟩ :=
        hN.isClosed_compl.isCompact.exists_isMaxOn h (continuous_pointWeight hT p).continuousOn
      exact ⟨_, ⟨(pointWeight_mem_Icc hT q₀ p).1, hlt q₀ hq₀⟩, fun q hq => hmax hq⟩
  refine ⟨(1 - m) / 2, ⟨by linarith [hm.2], by linarith [hm.1]⟩, fun q hq => by_contra fun h => ?_⟩
  linarith [hbound q h, hm.2]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A chart round a vertex that stays in its star. -/
theorem exists_chart_in_star {p : M} (hp : 0 < pointWeight hT p p) :
    ∃ ι : EuclideanSpace ℝ (Fin 3) → M, IsOpenEmbedding ι ∧ ι 0 = p ∧
      ∀ z, 0 < pointWeight hT (ι z) p := by
  set φ := chartAt (EuclideanSpace ℝ (Fin 3)) p
  have hmem : p ∈ φ.source := mem_chart_source _ p
  have hW : IsOpen (φ '' (φ.source ∩ {q | 0 < pointWeight hT q p})) :=
    φ.isOpen_image_of_subset_source (φ.open_source.inter
      (isOpen_lt continuous_const (continuous_pointWeight hT p))) Set.inter_subset_left
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW (φ p) ⟨p, ⟨hmem, hp⟩, rfl⟩
  let u := OpenPartialHomeomorph.univBall (φ p) r
  have hu : ∀ z, u z ∈ Metric.ball (φ p) r := fun z =>
    OpenPartialHomeomorph.univBall_target (φ p) hr ▸
      u.map_source (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
  have hsrc : (u.trans φ.symm).source = Set.univ := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.univBall_source, Set.univ_inter]
    refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨q, hq, he⟩ := hball (hu z)
    change u z ∈ φ.target
    rw [← he]
    exact φ.map_source hq.1
  refine ⟨u.trans φ.symm, OpenPartialHomeomorph.isOpenEmbedding _ hsrc, ?_, fun z => ?_⟩
  · change φ.symm (u 0) = p
    rw [OpenPartialHomeomorph.univBall_apply_zero, φ.left_inv hmem]
  · obtain ⟨q, hq, he⟩ := hball (hu z)
    change 0 < pointWeight hT (φ.symm (u z)) p
    rw [← he, φ.left_inv hq.1]
    exact hq.2

/-- A cocycle modulo two on the link of a vertex is a coboundary. -/
theorem exists_starPotential {p : M} (hp : ∃ t a, cornerPoint hT t a = p)
    (c : StarFace hT p → ZMod 2) (hc : ∀ t, ∑ f ∈ coneSides hT p t, c f = 0) :
    ∃ s : StarEdge hT p → ZMod 2, ∀ f, c f = ∑ v ∈ coneEnds hT p f, s v := by
  have hp1 : pointWeight hT p p = 1 := by
    obtain ⟨t, a, rfl⟩ := hp
    rw [pointWeight_cornerPoint, if_pos rfl]
  obtain ⟨ι, hι, hι0, hιpos⟩ := exists_chart_in_star hT (p := p) (by rw [hp1]; norm_num)
  obtain ⟨ε, hε01, hnear⟩ :=
    exists_weight_bound hT hι.isOpen_range (p := p) ⟨0, hι0⟩
  have hε : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε01.1.le, hε01.2.le⟩
  have := simplyConnectedSpace_compl_origin
  have : LocallyPathConnectedSpace ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
    isOpen_compl_singleton.locallyPathConnectedSpace
  -- a trivialisation of the cocycle on the punctured chart
  obtain ⟨s, hsloc, hsdiff⟩ := exists_potential
    (A := ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))) (V := StarEdge hT p)
    (U := fun e => {z | 0 < edgeWeightAt hT e.1 (ι z.1)})
    (fun e => isOpen_lt continuous_const
      ((continuous_edgeWeightAt hT e.1).comp (hι.continuous.comp continuous_subtype_val)))
    (fun z => by
      obtain ⟨t, x, hx⟩ := exists_tetMap_eq hT (ι z.1)
      have hpos := hιpos z.1
      obtain ⟨a, ha⟩ : ∃ a, cornerPoint hT t a = p := by
        by_contra h
        rw [← hx, pointWeight_tetMap_of_ne hT (fun a e => h ⟨a, e⟩)] at hpos
        exact lt_irrefl _ hpos
      rw [← hx, ← ha, pointWeight_tetMap_cornerPoint] at hpos
      obtain ⟨b, hb, hxb⟩ : ∃ b, a ≠ b ∧ 0 < (x : Fin 4 → ℝ) b := by
        by_contra h
        have hone : (x : Fin 4 → ℝ) a = 1 := by
          rw [← stdSimplex.sum_eq_one x, sum_eq_single a (fun b _ hb => le_antisymm
            (not_lt.1 fun hlt => h ⟨b, hb.symm, hlt⟩) (stdSimplex.zero_le x b)) (by simp)]
        have h1 : pointWeight hT (ι z.1) p = 1 := by
          rw [← hx, ← ha, pointWeight_tetMap_cornerPoint]
          exact hone
        exact z.2 (hι.injective ((eq_cornerPoint_of_pointWeight_eq_one hT h1).trans hι0.symm))
      refine ⟨coneEdge ha hb, ?_⟩
      show 0 < edgeWeightAt hT _ (ι z.1)
      rw [← hx]
      exact (edgeWeightAt_pos_iff hT).2 ⟨a, b, hb, rfl, hpos, hxb⟩)
    (g := fun e e' z => faceValue hT c e e' (ι z.1))
    (fun e e' z hz => (hι.continuous.comp continuous_subtype_val).continuousAt.eventually
      (eventually_faceValue_eq hT c hz.1 hz.2))
    (fun e e' e'' z hz => faceValue_add hT hc hz.1.1 hz.1.2 hz.2)
  -- the points near the vertex on the edges and faces lift to the chart
  have hweight : ∀ (t : T.Tet) (a b b' : Fin 4) (r : I), cornerPoint hT t a = p → a ≠ b → a ≠ b' →
      pointWeight hT (tetMap hT t (nearPoint hε r a b b')) p = 1 - ε :=
    fun t a b b' r ha hb hb' => by
      rw [← ha, pointWeight_tetMap_cornerPoint]
      simp [nearPoint_apply, hb, hb']
  have hlift : ∀ (t : T.Tet) (a b b' : Fin 4) (r : I), cornerPoint hT t a = p → a ≠ b → a ≠ b' →
      ∃ z : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))),
        ι z.1 = tetMap hT t (nearPoint hε r a b b') := fun t a b b' r ha hb hb' => by
    obtain ⟨z, hz⟩ := hnear _ (hweight t a b b' r ha hb hb').ge
    refine ⟨⟨z, fun h => ?_⟩, hz⟩
    have h' := hweight t a b b' r ha hb hb'
    rw [← hz, show z = 0 from h, hι0, hp1] at h'
    linarith [hε01.1]
  -- along a face the potential of an end is constant up to the middle
  have hpos : ∀ (t : T.Tet) (a b b' : Fin 4) (r : I), a ≠ b → a ≠ b' → b ≠ b' →
      0 < (nearPoint hε r a b b' : Fin 4 → ℝ) a ∧ 0 < (nearPoint hε r a b b' : Fin 4 → ℝ) b :=
    fun t a b b' r hb hb' hbb => by
      have hr := r.2.2
      simp [nearPoint_apply, hb, hb', hbb, hb.symm]
      exact ⟨hε01.2, mul_pos hε01.1 (by linarith)⟩
  have hedge : ∀ (t : T.Tet) (a b b' : Fin 4) (ha : cornerPoint hT t a = p) (hb : a ≠ b),
      a ≠ b' → b ≠ b' → ∀ z₀ z₁ : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))),
        ι z₀.1 = tetMap hT t (nearPoint hε 0 a b b') →
        ι z₁.1 = tetMap hT t (nearPoint hε 1 a b b') →
          s (coneEdge ha hb) z₀ = s (coneEdge ha hb) z₁ := by
    intro t a b b' ha hb hb' hbb z₀ z₁ h₀ h₁
    choose z hz using fun r => hlift t a b b' r ha hb hb'
    have hzc : Continuous z := by
      rw [(hι.isInducing.comp IsInducing.subtypeVal).continuous_iff]
      refine Continuous.congr ((continuous_tetMap hT t).comp ?_) fun r => (hz r).symm
      refine Continuous.subtype_mk (continuous_pi fun l => ?_) _
      simp only [nearCoords, Pi.add_apply, Pi.single_apply]
      split_ifs <;> fun_prop
    have hconst : IsLocallyConstant fun r => s (coneEdge ha hb) (z r) := by
      refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun r => ?_
      refine hzc.continuousAt.eventually (hsloc _ (z r) ?_)
      show 0 < edgeWeightAt hT _ (ι (z r).1)
      rw [hz]
      exact (edgeWeightAt_pos_iff hT).2 ⟨a, b, hb, rfl, hpos t a b b' r hb hb' hbb⟩
    rw [show z₀ = z 0 from Subtype.ext (hι.injective (h₀.trans (hz 0).symm)),
      show z₁ = z 1 from Subtype.ext (hι.injective (h₁.trans (hz 1).symm))]
    exact hconst.apply_eq_of_preconnectedSpace 0 1
  choose rt ra rb hra hrab hre using fun e : StarEdge hT p => exists_edgeOf_starEdge e
  choose rz hrz using fun e => hlift (rt e) (ra e) (rb e) (rb e) 0 (hra e) (hrab e) (hrab e)
  refine ⟨fun e => s e (rz e), fun f => ?_⟩
  obtain ⟨hi, ha⟩ := coneIndex_spec f.2
  set t := (T.side (f.1, false)).1
  set i := (T.side (f.1, false)).2
  set a := coneIndex hT p f.2
  obtain ⟨b, b', hb, hb', hbb, hib, hib', hall⟩ : ∃ b b', a ≠ b ∧ a ≠ b' ∧ b ≠ b' ∧ i ≠ b ∧
      i ≠ b' ∧ ∀ d, d ≠ i → d = a ∨ d = b ∨ d = b' :=
    exists_others a i hi
  have hface : (T.side.symm (t, i)).1 = f.1 := by simp [t, i]
  have hends : coneEnds hT p f = {coneEdge ha hb, coneEdge ha hb'} := by
    refine (eq_of_subset_of_card_le (fun e he => ?_) ?_).symm
    · simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact (mem_coneEnds_iff ha hface).2 ⟨b, hib.symm, hb.symm, rfl⟩
      · exact (mem_coneEnds_iff ha hface).2 ⟨b', hib'.symm, hb'.symm, rfl⟩
    · rw [card_coneEnds, card_pair fun h => hbb
        (edgeOf_injective_left hT hb hb' (congrArg Subtype.val h))]
  have hne : coneEdge (p := p) ha hb ≠ coneEdge ha hb' := fun h =>
    hbb (edgeOf_injective_left hT hb hb' (congrArg Subtype.val h))
  obtain ⟨zm, hzm⟩ := hlift t a b b' 1 ha hb hb'
  have hsym : nearPoint hε 1 a b b' = nearPoint hε 1 a b' b := stdSimplex.ext (funext fun d => by
    simp [nearPoint_apply]
    split_ifs <;> ring)
  have hval : ∀ (d d' : Fin 4) (hd : a ≠ d), a ≠ d' → d ≠ d' →
      ι zm.1 = tetMap hT t (nearPoint hε 1 a d d') →
        s (coneEdge ha hd) (rz (coneEdge ha hd)) = s (coneEdge ha hd) zm := by
    intro d d' hd hd' hdd hmid
    refine hedge t a d d' ha hd hd' hdd _ _ ?_ hmid
    rw [hrz, tetMap_nearPoint_eq hT hε (hrab _) hd ((hra _).trans ha.symm) (hre _)]
    exact congrArg (tetMap hT t) (stdSimplex.ext (funext fun l => by simp [nearPoint_apply]))
  have hzb : 0 < edgeWeightAt hT (coneEdge (p := p) ha hb).1 (ι zm.1) := by
    rw [hzm]
    exact (edgeWeightAt_pos_iff hT).2 ⟨a, b, hb, rfl, hpos t a b b' 1 hb hb' hbb⟩
  have hzb' : 0 < edgeWeightAt hT (coneEdge (p := p) ha hb').1 (ι zm.1) := by
    rw [hzm, hsym]
    exact (edgeWeightAt_pos_iff hT).2 ⟨a, b', hb', rfl, hpos t a b' b 1 hb' hb hbb.symm⟩
  have hcf : faceValue hT c (coneEdge ha hb) (coneEdge ha hb') (ι zm.1) = c f := by
    refine faceValue_eq hT c hzb hzb' hne (by rw [hends]; simp) (by rw [hends]; simp) ?_
    rw [hzm]
    refine (faceWeightAt_pos_iff hT).2 ⟨i, hface, fun d hd => ?_⟩
    rcases hall d hd with rfl | rfl | rfl
    · exact (hpos t a b b' 1 hb hb' hbb).1
    · exact (hpos t a d b' 1 hb hb' hbb).2
    · rw [hsym]
      exact (hpos t a d b 1 hb' hb hbb.symm).2
  have key : ∀ u v w : ZMod 2, u = v + w → w = u + v := by decide
  rw [hends, sum_pair hne, hval b b' hb hb' hbb hzm,
    hval b' b hb' hb hbb.symm (hzm.trans (congrArg _ hsym))]
  exact key _ _ _ ((hsdiff _ _ zm ⟨hzb, hzb'⟩).trans (by rw [hcf]))

/-- The link of a vertex of a quasi-regular triangulation of a 3-manifold as a sphere. -/
def vertexSphere (p : M) (hp : ∃ t a, cornerPoint hT t a = p) :
    LinkSphere (StarTet hT p) (StarFace hT p) (StarEdge hT p) where
  sides := coneSides hT p
  ends := coneEnds hT p
  card_ends := card_coneEnds
  card_sides := card_coneSides
  sides_at := card_coneSides_at
  two_triangles := card_filter_mem_coneSides
  linked := isLinkedSet_coneSides
  ring := isLinkedSet_coneSides_at
  exists_edge := exists_mem_coneEnds_of_starEdge
  euler := by
    obtain ⟨t, a, ha⟩ := hp
    obtain ⟨b, hb⟩ := exists_ne a
    have : Nonempty (StarTet hT p) := ⟨⟨t, a, ha⟩⟩
    have : Nonempty (StarEdge hT p) := ⟨coneEdge ha hb.symm⟩
    exact card_add_card_eq_of_potentials (coneSides hT p) (coneEnds hT p) card_coneEnds
      card_coneSides_at card_filter_mem_coneSides exists_mem_coneEnds_of_starEdge
      (fun t _ he _ he' => exists_mem_coneEnds t he he') isLinkedSet_coneSides
      (exists_starPotential hT ⟨t, a, ha⟩)

/-- The sides of the sphere at a vertex. -/
theorem vertexSphere_sides (p : M) (hp : ∃ t a, cornerPoint hT t a = p) :
    (vertexSphere hT p hp).sides = coneSides hT p :=
  rfl

/-- The ends of the sphere at a vertex. -/
theorem vertexSphere_ends (p : M) (hp : ∃ t a, cornerPoint hT t a = p) :
    (vertexSphere hT p hp).ends = coneEnds hT p :=
  rfl

end SpineCalculus

end
