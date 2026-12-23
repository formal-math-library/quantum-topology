/-
The marks of the codes of configurations near a strand along a ray with its two markers.
-/
import Canon.Lemmas.Reidemeister.LabelledReadOff
import Canon.Lemmas.Reidemeister.PolygonPlanar
import Canon.Lemmas.Reidemeister.ReadOffIso
import Canon.Lemmas.Reidemeister.RegularStability
import Canon.Lemmas.Reidemeister.Weighted.RayLoop

/-!
# Configurations in the regions of a ray loop

Closed polygons that lie in the regions of a strand along a ray, its two markers and a link keep
the marks of their labelled codes as long as the strand and the markers stay near a configuration
with marks, and the code of the link polygons alone is planar.

## Main results

* `Reidemeister.isOpen_setOf_edgesIn`: lying in given open sets is an open condition.
* `Reidemeister.Regular.comp`, `Reidemeister.IsEmbedded.comp_map`: restriction to some components.
* `Reidemeister.exists_isOpen_marks`: the open set for the strand and the markers.
-/

open Set Filter Topology
open Diagram (vertProj)

namespace Reidemeister

/-- Lying in given open sets is an open condition on finite configurations. -/
theorem isOpen_setOf_edgesIn {ι E : Type*} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (next : ι → ι) {Ω : ι → Set E} (hΩ : ∀ a, IsOpen (Ω a)) :
    IsOpen {v : ι → E | EdgesIn next Ω v} := by
  have h : {v : ι → E | EdgesIn next Ω v} =
      ⋂ a, {v : ι → E | ∀ s ∈ Icc (0 : ℝ) 1, edgePoint next v a s ∈ Ω a} := by
    ext v
    simp [EdgesIn]
  rw [h]
  refine isOpen_iInter_of_finite fun a => isOpen_iff_mem_nhds.2 fun v hv => ?_
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
  have hc : Continuous fun z : (ι → E) × ℝ => edgePoint next z.1 a z.2 := by
    unfold edgePoint
    fun_prop
  exact hc.continuousAt.preimage_mem_nhds ((hΩ a).mem_nhds (hv s hs))

section Restrict

variable {ι ι' : Type*} {next : ι → ι} {next' : ι' → ι'} {φ : ι' → ι}
  {v : ι → EuclideanSpace ℝ (Fin 3)}

/-- The edge points of a restricted configuration. -/
theorem edgePoint_comp (hφ : ∀ a, next (φ a) = φ (next' a)) (a : ι') (s : ℝ) :
    edgePoint next' (fun a => v (φ a)) a s = edgePoint next v (φ a) s := by
  simp only [edgePoint, hφ]

/-- The crossing parameters of a restricted configuration. -/
theorem crossParam_comp (hφ : ∀ a, next (φ a) = φ (next' a)) (a b : ι') :
    crossParam next' (fun a => v (φ a)) a b = crossParam next v (φ a) (φ b) := by
  simp only [crossParam, edgeVec, hφ]

/-- The crossings of a restricted configuration. -/
theorem cross_comp (hφ : ∀ a, next (φ a) = φ (next' a)) (a b : ι') :
    Cross next' (fun a => v (φ a)) a b ↔ Cross next v (φ a) (φ b) := by
  simp only [Cross, crossParam, edgeVec, hφ]

/-- The upper edges of a restricted configuration. -/
theorem isOver_comp (hφ : ∀ a, next (φ a) = φ (next' a)) (a b : ι') :
    IsOver next' (fun a => v (φ a)) a b ↔ IsOver next v (φ a) (φ b) := by
  simp only [IsOver, edgePoint_comp hφ, crossParam_comp hφ]

/-- The sides of crossing of a restricted configuration. -/
theorem isLeft_comp (hφ : ∀ a, next (φ a) = φ (next' a)) (a b : ι') :
    IsLeft next' (fun a => v (φ a)) a b ↔ IsLeft next v (φ a) (φ b) := by
  simp only [IsLeft, edgeVec, hφ]

/-- Some components of a configuration in regular position are in regular position. -/
theorem Regular.comp (hv : Regular next v) (hinj : Function.Injective φ)
    (hφ : ∀ a, next (φ a) = φ (next' a)) : Regular next' fun a => v (φ a) := by
  refine ⟨fun a b s hs t ht h => ?_, fun a b c s hs t ht u hu h h' => ?_⟩
  · rw [edgePoint_comp hφ, edgePoint_comp hφ] at h
    refine (hv.pair _ _ s hs t ht h).imp (fun h => ⟨hinj h.1, h.2⟩) fun h => ?_
    simpa only [edgeVec, hφ] using h
  · rw [edgePoint_comp hφ, edgePoint_comp hφ] at h h'
    exact (hv.triple _ _ _ s hs t ht u hu h h').imp (fun h => hinj h)
      (Or.imp (fun h => hinj h) fun h => hinj h)

/-- Some components of an embedded configuration are embedded. -/
theorem IsEmbedded.comp_map (hv : IsEmbedded next v) (hinj : Function.Injective φ)
    (hφ : ∀ a, next (φ a) = φ (next' a)) : IsEmbedded next' fun a => v (φ a) := by
  intro a b s hs t ht h
  rw [edgePoint_comp hφ, edgePoint_comp hφ] at h
  exact ⟨hinj (hv _ _ s hs t ht h).1, (hv _ _ s hs t ht h).2⟩

end Restrict

section Crossings

variable {κ : Type*} [Finite κ] {m : ℕ} [NeZero m] {v : κ × ZMod m → EuclideanSpace ℝ (Fin 3)}
  {n : ℕ} {pt : Fin n → Bool → κ × ℝ} {sgn : Fin n → Bool} {nxt : Fin n × Bool → Fin n × Bool}
  {loops : ℕ}

/-- The crossings of data read off a configuration in regular position are the crossing pairs of
edges, the upper edge first, with the passages at the crossing parameters. -/
theorem GaussReadOff.exists_equiv_cross
    (h : GaussReadOff (fun _ => (m : ℝ)) (polyCurve v) pt sgn nxt loops)
    (hv : Regular (cyclicNext κ m) v) :
    ∃ e : Fin n ≃ {p : (κ × ZMod m) × (κ × ZMod m) //
        Cross (cyclicNext κ m) v p.1 p.2 ∧ IsOver (cyclicNext κ m) v p.1 p.2},
      (∀ c b, SamePoint (fun _ => (m : ℝ)) (pt c b) (crossingPt v (e c) b)) ∧
        ∀ c, sgn c = true ↔ IsLeft (cyclicNext κ m) v (e c).1.1 (e c).1.2 := by
  obtain ⟨sgn', nxt', loops', h', hs⟩ := hv.exists_gaussReadOff h.isEmbedded
  obtain ⟨e, he, hes, -⟩ := h.exists_equiv (fun i => periodic_polyCurve v i) h'
  exact ⟨e, he, fun c => by rw [← hes c]; exact hs (e c)⟩

end Crossings

variable {k m : ℕ} [NeZero m]

variable {v : (Fin k ⊕ Fin 3) × ZMod m → EuclideanSpace ℝ (Fin 3)}

omit [NeZero m] in
/-- In the regions, a crossing is one of the link, of the link over the strand, or of two of the
strand and the markers. -/
theorem crossing_cases (hv : EdgesIn (cyclicNext (Fin k ⊕ Fin 3) m) (fun a => rayRegion k a.1) v)
    {a b : (Fin k ⊕ Fin 3) × ZMod m} (hc : Cross (cyclicNext _ m) v a b)
    (ho : IsOver (cyclicNext _ m) v a b) :
    (∃ i j, a.1 = .inl i ∧ b.1 = .inl j) ∨ (∃ i, a.1 = .inl i ∧ b.1 = .inr 0) ∨
      ∃ i j, a.1 = .inr i ∧ b.1 = .inr j := by
  have hP := hv a _ (Ioo_subset_Icc_self hc.2.1)
  have hQ := hv b _ (Ioo_subset_Icc_self hc.2.2)
  have hsh : vertProj (edgePoint (cyclicNext _ m) v a (crossParam (cyclicNext _ m) v a b)) =
      vertProj (edgePoint (cyclicNext _ m) v b (crossParam (cyclicNext _ m) v b a)) := by
    have h := shadowEq_crossParam hc.1
    simp [vertProj, h.1, h.2]
  have hz : (edgePoint (cyclicNext _ m) v b (crossParam (cyclicNext _ m) v b a)) 2 <
      (edgePoint (cyclicNext _ m) v a (crossParam (cyclicNext _ m) v a b)) 2 := ho
  obtain ⟨i | i, A⟩ := a <;> obtain ⟨j | j, B⟩ := b
  · exact Or.inl ⟨i, j, rfl, rfl⟩
  · refine Or.inr (Or.inl ⟨i, rfl, ?_⟩)
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · rfl
    all_goals
      simp [rayRegion] at hP hQ
      rw [hsh] at hP
      linarith [hP.1, hP.2.1, hQ.1]
  · exfalso
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals
      simp [rayRegion] at hP hQ
      linarith [hQ.2.2]
  · exact Or.inr (Or.inr ⟨i, j, rfl, rfl⟩)

/-- A crossing pair of a marker over the strand, of a given sign. -/
def IsMarkerPair (v : (Fin k ⊕ Fin 3) × ZMod m → EuclideanSpace ℝ (Fin 3)) (a : Fin k ⊕ Fin 3)
    (s : Bool) (p : ((Fin k ⊕ Fin 3) × ZMod m) × ((Fin k ⊕ Fin 3) × ZMod m)) : Prop :=
  Cross (cyclicNext _ m) v p.1 p.2 ∧ IsOver (cyclicNext _ m) v p.1 p.2 ∧ p.1.1 = a ∧
    p.2.1 = .inr 0 ∧ (IsLeft (cyclicNext _ m) v p.1 p.2 ↔ s = true)

variable {n : ℕ} {pt : Fin n → Bool → (Fin k ⊕ Fin 3) × ℝ} {sgn : Fin n → Bool}
  {nxt : Fin n × Bool → Fin n × Bool} {loops : ℕ}

/-- Where every crossing with a marker above is one with the strand below, the crossings of a
marker of given sign are the marker pairs. -/
theorem existsUnique_marker_iff
    (h : GaussReadOff (fun _ => (m : ℝ)) (polyCurve v) pt sgn nxt loops)
    (hv : Regular (cyclicNext _ m) v) {a : Fin k ⊕ Fin 3} (s : Bool)
    (hU : ∀ c, (pt c true).1 = a → (pt c false).1 = .inr 0) :
    (∃! c, (pt c true).1 = a ∧ sgn c = s) ↔ ∃! p, IsMarkerPair v a s p := by
  obtain ⟨e, he, hs⟩ := h.exists_equiv_cross hv
  have key : ∀ c, ((pt c true).1 = a ∧ sgn c = s) ↔ IsMarkerPair v a s (e c).1 := by
    intro c
    have h1 : (pt c true).1 = (e c).1.1.1 := (he c true).1
    have h2 : (pt c false).1 = (e c).1.2.1 := (he c false).1
    constructor
    · rintro ⟨hca, rfl⟩
      exact ⟨(e c).2.1, (e c).2.2, h1.symm.trans hca, h2.symm.trans (hU c hca), (hs c).symm⟩
    · rintro ⟨-, -, h3, -, h5⟩
      exact ⟨h1.trans h3, Bool.eq_iff_iff.2 ((hs c).trans h5)⟩
  constructor
  · rintro ⟨c, hc, hu⟩
    refine ⟨(e c).1, (key c).1 hc, fun p hp => ?_⟩
    obtain ⟨c', hc'⟩ := e.surjective ⟨p, hp.1, hp.2.1⟩
    have hp' : IsMarkerPair v a s (e c').1 := by rw [hc']; exact hp
    rw [← hu c' ((key c').2 hp'), hc']
  · rintro ⟨p, hp, hu⟩
    obtain ⟨c, hc⟩ := e.surjective ⟨p, hp.1, hp.2.1⟩
    refine ⟨c, (key c).2 (by rw [hc]; exact hp), fun c' hc' => e.injective ?_⟩
    rw [hc]
    exact Subtype.ext (hu _ ((key c').1 hc'))

/-- The code of the link alone is planar. -/
theorem hasPlanarRest_of_regular
    (h : GaussReadOff (fun _ => (m : ℝ)) (polyCurve v) pt sgn nxt loops)
    [h.toGaussCode.Planar] (hv : Regular (cyclicNext _ m) v) :
    (rayMarkers k).HasPlanarRest h.labelledCode := by
  classical
  obtain ⟨e, he, hs⟩ := h.exists_equiv_cross hv
  let φ : Fin k × ZMod m → (Fin k ⊕ Fin 3) × ZMod m := fun a => (.inl a.1, a.2)
  have hφi : Function.Injective φ := fun a b hab =>
    Prod.ext (Sum.inl_injective (congrArg Prod.fst hab :)) (congrArg Prod.snd hab :)
  have hφ : ∀ a, cyclicNext _ m (φ a) = φ (cyclicNext _ m a) := fun _ => rfl
  have hvL := hv.comp hφi hφ
  obtain ⟨sgnL, nxtL, loopsL, hL, -⟩ := hvL.exists_gaussReadOff (h.isEmbedded.comp_map hφi hφ)
  obtain ⟨nL, ⟨eF⟩⟩ := Finite.exists_equiv_fin {p : (Fin k × ZMod m) × (Fin k × ZMod m) //
    Cross (cyclicNext _ m) (fun a => v (φ a)) p.1 p.2 ∧
      IsOver (cyclicNext _ m) (fun a => v (φ a)) p.1 p.2}
  replace hL := hL.relabel eF
  have := hL.planar_of_regular hvL
  obtain ⟨eL, heL, hsL⟩ := hL.exists_equiv_cross hvL
  let g : Fin nL → Fin n := fun a => e.symm ⟨(φ (eL a).1.1, φ (eL a).1.2),
    (cross_comp hφ _ _).1 (eL a).2.1, (isOver_comp hφ _ _).1 (eL a).2.2⟩
  have hg : ∀ a, (e (g a)).1 = (φ (eL a).1.1, φ (eL a).1.2) := fun a => by
    simp only [g, Equiv.apply_symm_apply]
  have hgi : Function.Injective g := by
    intro a b hab
    have h1 := hg a
    rw [hab, hg b] at h1
    exact eL.injective (Subtype.ext (Prod.ext (hφi (congrArg Prod.fst h1).symm)
      (hφi (congrArg Prod.snd h1).symm)))
  have hlab : ∀ c b, (pt c b).1 = (crossingPt v (e c) b).1 := fun c b => (he c b).1
  have hgr : ∀ c, c ∈ (rayMarkers k).auxList h.labelledCode ↔ ∀ a, g a ≠ c := by
    intro c
    refine ((rayMarkers k).mem_auxList (X := h.labelledCode) (c := c)).trans ⟨?_, ?_⟩
    · rintro hc a rfl
      apply hc
      refine ⟨(isLink_rayMarkers_iff _).2 ⟨(eL a).1.1.1, (hlab _ true).trans ?_⟩,
        (isLink_rayMarkers_iff _).2 ⟨(eL a).1.2.1, (hlab _ false).trans ?_⟩⟩
      · exact congrArg (fun p => p.1.1) (hg a)
      · exact congrArg (fun p => p.2.1) (hg a)
    · rintro hc ⟨h1, h2⟩
      obtain ⟨i, hi⟩ := (isLink_rayMarkers_iff _).1 h1
      obtain ⟨j, hj⟩ := (isLink_rayMarkers_iff _).1 h2
      have hp : φ (i, (e c).1.1.2) = (e c).1.1 ∧ φ (j, (e c).1.2.2) = (e c).1.2 :=
        ⟨Prod.ext ((hlab c true).symm.trans hi).symm rfl,
          Prod.ext ((hlab c false).symm.trans hj).symm rfl⟩
      obtain ⟨a, ha⟩ := eL.surjective ⟨((i, (e c).1.1.2), (j, (e c).1.2.2)),
        (cross_comp hφ _ _).2 (hp.1.symm ▸ hp.2.symm ▸ (e c).2.1),
        (isOver_comp hφ _ _).2 (hp.1.symm ▸ hp.2.symm ▸ (e c).2.2)⟩
      refine hc a (e.injective (Subtype.ext ?_))
      rw [hg a, ha]
      exact Prod.ext hp.1 hp.2
  let p₀ : Fin nL × Bool → (Fin k ⊕ Fin 3) × ℝ := fun q =>
    (.inl (crossingPt _ (eL q.1) q.2).1, (crossingPt _ (eL q.1) q.2).2)
  let p : Fin n × Bool → (Fin k ⊕ Fin 3) × ℝ := fun q => crossingPt v (e q.1) q.2
  have hpp : ∀ q : Fin nL × Bool, p (g q.1, q.2) = p₀ q := by
    rintro ⟨a, b⟩
    have h1 := congrArg Prod.fst (hg a)
    have h2 := congrArg Prod.snd (hg a)
    cases b
    · simp only [p, p₀, crossingPt, visitPt, cond_false, h1, h2, crossParam_comp hφ]
      rfl
    · simp only [p, p₀, crossingPt, visitPt, cond_true, h1, h2, crossParam_comp hφ]
      rfl
  have hnext₀ : ∀ q, IsNextPassage (fun _ => (m : ℝ)) p₀ q (hL.toGaussCode.nxt q) := by
    intro q
    obtain ⟨h1, l, h2, h3, h4⟩ :=
      IsNextPassage.congr (fun q : Fin nL × Bool => heL q.1 q.2) (hL.next q)
    exact ⟨congrArg Sum.inl h1, l, h2, h3, fun c l hc => h4 c l (Sum.inl_injective hc)⟩
  have hnext : ∀ q, IsNextPassage (fun _ => (m : ℝ)) p q (h.toGaussCode.nxt q) := fun q =>
    IsNextPassage.congr (fun q : Fin n × Bool => he q.1 q.2) (h.next q)
  have hinj : ∀ q q', SamePoint (fun _ => (m : ℝ)) (p q) (p q') → q = q' := fun q q' hqq =>
    h.inj' q q' ((he q.1 q.2).trans (hqq.trans (he q'.1 q'.2).symm))
  have hloops : h.toGaussCode.loops =
      Nat.card {i : Fin k ⊕ Fin 3 // ∀ q : Fin n × Bool, (p q).1 ≠ i} := by
    rw [GaussReadOff.toGaussCode_loops, h.loops_eq]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ⟨fun hi q => ?_, fun hi c b => ?_⟩)
    · simpa [p, hlab] using hi q.1 q.2
    · simpa [p, hlab] using hi (c, b)
  obtain ⟨hkill, -⟩ := GaussCode.killList_nxt_map_of_pos h.toGaussCode hnext₀ rfl hinj hnext hloops
    ((rayMarkers k).nodup_auxList h.labelledCode) (fun q => (g q.1, q.2))
    (fun q hq => (hgr _).1 hq q.1 rfl)
    (fun c hc => by
      by_contra hcon
      exact hc ((hgr c.1).2 fun a ha => hcon ⟨(a, c.2), Prod.ext ha rfl⟩))
    (fun q => by rw [hpp]) (fun q q' l _ => by rw [hpp, hpp])
  refine ⟨nL, hL.toGaussCode, g, inferInstance, hgi, hgr, fun q => ?_, fun a => ?_⟩
  · exact hkill q
  · refine Bool.eq_iff_iff.2 ((hs (g a)).trans ?_)
    rw [hg a, ← isLeft_comp hφ]
    exact (hsL a).symm

/-- **Near a configuration with marks the marks are kept.**  Let a configuration in regular
position have a labelled code with marks.  Then the strand and the markers have a neighbourhood
such that every configuration in the regions with strand and markers in it, in regular position,
has codes with marks and with planar rest. -/
theorem exists_isOpen_marks {v₀ : (Fin k ⊕ Fin 3) × ZMod m → EuclideanSpace ℝ (Fin 3)}
    (hv₀ : Regular (cyclicNext _ m) v₀) (he₀ : IsEmbedded (cyclicNext _ m) v₀)
    (h₀ : GaussReadOff (fun _ => (m : ℝ)) (polyCurve v₀) pt sgn nxt loops) [h₀.toGaussCode.Planar]
    (hM : (rayMarkers k).Marks h₀.labelledCode) :
    ∃ W : Set (Fin 3 × ZMod m → EuclideanSpace ℝ (Fin 3)), IsOpen W ∧
      (fun p => v₀ (.inr p.1, p.2)) ∈ W ∧
      ∀ v : (Fin k ⊕ Fin 3) × ZMod m → EuclideanSpace ℝ (Fin 3),
        EdgesIn (cyclicNext _ m) (fun a => rayRegion k a.1) v →
        (fun p => v (.inr p.1, p.2)) ∈ W → Regular (cyclicNext _ m) v →
        ∀ {n' : ℕ} {pt' : Fin n' → Bool → (Fin k ⊕ Fin 3) × ℝ} {sgn' : Fin n' → Bool}
          {nxt' : Fin n' × Bool → Fin n' × Bool} {loops' : ℕ}
          (h : GaussReadOff (fun _ => (m : ℝ)) (polyCurve v) pt' sgn' nxt' loops')
          (_ : h.toGaussCode.Planar),
          (rayMarkers k).Marks h.labelledCode ∧ (rayMarkers k).HasPlanarRest h.labelledCode := by
  let φ : Fin 3 × ZMod m → (Fin k ⊕ Fin 3) × ZMod m := fun a => (.inr a.1, a.2)
  have hφi : Function.Injective φ := fun a b hab =>
    Prod.ext (Sum.inr_injective (congrArg Prod.fst hab :)) (congrArg Prod.snd hab :)
  have hφ : ∀ a, cyclicNext _ m (φ a) = φ (cyclicNext _ m a) := fun _ => rfl
  obtain ⟨W, hW, hWo, hW₀⟩ := eventually_nhds_iff.1 <|
    Regular.eventually_agree (X := Fin 3 × ZMod m → EuclideanSpace ℝ (Fin 3))
      (v := fun w => w) (x₀ := fun p => v₀ (φ p)) (cyclicNext_injective _ m)
      (fun a => (continuous_apply a).continuousAt) (he₀.comp_map hφi hφ) (hv₀.comp hφi hφ)
  refine ⟨W, hWo, hW₀, fun v hreg hvW hv {n' pt' sgn' nxt' loops'} h _ =>
    ⟨?_, hasPlanarRest_of_regular h hv⟩⟩
  have hA := (hW _ hvW).2
  have hcross : ∀ {a b : (Fin k ⊕ Fin 3) × ZMod m} {i j : Fin 3}, a.1 = .inr i → b.1 = .inr j →
      ((Cross (cyclicNext _ m) v a b ↔ Cross (cyclicNext _ m) v₀ a b) ∧
        (Cross (cyclicNext _ m) v a b →
          (IsOver (cyclicNext _ m) v a b ↔ IsOver (cyclicNext _ m) v₀ a b) ∧
            (IsLeft (cyclicNext _ m) v a b ↔ IsLeft (cyclicNext _ m) v₀ a b))) := by
    rintro ⟨_, A⟩ ⟨_, B⟩ i j rfl rfl
    have hc : Cross (cyclicNext _ m) v₀ (.inr i, A) (.inr j, B) ↔
        Cross (cyclicNext _ m) v (.inr i, A) (.inr j, B) :=
      ((cross_comp (φ := φ) hφ (i, A) (j, B)).symm.trans (hA.cross (i, A) (j, B))).trans
        (cross_comp (φ := φ) hφ (i, A) (j, B))
    refine ⟨hc.symm, fun h => ?_⟩
    have h' : Cross (cyclicNext (Fin 3) m) (fun p => v₀ (φ p)) (i, A) (j, B) :=
      (cross_comp hφ _ _).2 (hc.2 h)
    exact ⟨(((isOver_comp (φ := φ) hφ (i, A) (j, B)).symm.trans (hA.over _ _ h')).trans
        (isOver_comp (φ := φ) hφ (i, A) (j, B))).symm,
      (((isLeft_comp (φ := φ) hφ (i, A) (j, B)).symm.trans (hA.left _ _ h')).trans
        (isLeft_comp (φ := φ) hφ (i, A) (j, B))).symm⟩
  obtain ⟨e₀, he₀', hs₀⟩ := h₀.exists_equiv_cross hv₀
  obtain ⟨e, he, hs⟩ := h.exists_equiv_cross hv
  have hU₀ : ∀ {i : Fin 3} (c : Fin n), (pt c true).1 = .inr i → (pt c false).1 = .inr 0 := by
    intro i c hc
    rcases hM.kind c with h1 | h1 | h1
    · have := h1.1
      change (rayMarkers k).IsLink (pt c true).1 at this
      rw [hc] at this
      fin_cases i <;> simp [rayMarkers, Markers.IsLink] at this
    · exact h1.2
    · exact h1.2
  have kinds : ∀ c, (∃ i j, (pt' c true).1 = .inl i ∧ (pt' c false).1 = .inl j) ∨
      (∃ i, (pt' c true).1 = .inl i ∧ (pt' c false).1 = .inr 0) ∨
      ∃ i : Fin 3, i ≠ 0 ∧ (pt' c true).1 = .inr i ∧ (pt' c false).1 = .inr 0 := by
    intro c
    have h1 : (pt' c true).1 = (e c).1.1.1 := (he c true).1
    have h2 : (pt' c false).1 = (e c).1.2.1 := (he c false).1
    rw [h1, h2]
    refine (crossing_cases hreg (e c).2.1 (e c).2.2).imp id (Or.imp id ?_)
    rintro ⟨i, j, hi, hj⟩
    obtain ⟨hc, hco⟩ := hcross hi hj
    obtain ⟨c₀, hc₀⟩ := e₀.surjective
      ⟨(e c).1, hc.1 (e c).2.1, (hco (e c).2.1).1.1 (e c).2.2⟩
    have h3 : (pt c₀ true).1 = .inr i :=
      ((he₀' c₀ true).1).trans ((congrArg (fun p => p.1.1.1) hc₀).trans hi)
    have h4 : (pt c₀ false).1 = (e c).1.2.1 :=
      ((he₀' c₀ false).1).trans (congrArg (fun p => p.1.2.1) hc₀)
    refine ⟨i, fun h0 => ?_, hi, h4.symm.trans (hU₀ c₀ h3)⟩
    subst h0
    rcases hM.kind c₀ with h5 | h5 | h5
    · exact h5.1.1 h3
    · exact h5.1.1 h3
    · rcases h5.1 with h6 | h6 <;> exact absurd (h3.symm.trans h6) (by simp [rayMarkers])
  refine ⟨fun c => ?_, fun a ha s => ?_⟩
  · rcases kinds c with ⟨i, j, h1, h2⟩ | ⟨i, h1, h2⟩ | ⟨i, hi, h1, h2⟩
    · left
      refine ⟨?_, ?_⟩ <;>
        simp [rayMarkers, Markers.IsLink, GaussReadOff.labelledCode, h1, h2]
    · refine Or.inr (Or.inl ⟨?_, h2⟩)
      change (rayMarkers k).IsLink (pt' c true).1
      simp [rayMarkers, Markers.IsLink, h1]
    · refine Or.inr (Or.inr ⟨?_, h2⟩)
      fin_cases i
      · exact absurd rfl hi
      · exact Or.inl h1
      · exact Or.inr h1
  · obtain ⟨i, rfl⟩ : ∃ i : Fin 3, a = .inr i := by rcases ha with rfl | rfl <;> exact ⟨_, rfl⟩
    have hU : ∀ c, (pt' c true).1 = .inr i → (pt' c false).1 = .inr 0 := by
      intro c hc
      rcases kinds c with ⟨_, _, h1, -⟩ | ⟨_, h1, -⟩ | ⟨_, -, -, h2⟩
      · simp [hc] at h1
      · simp [hc] at h1
      · exact h2
    refine (existsUnique_marker_iff h hv s hU).2 ?_
    refine (existsUnique_congr fun p => ?_).2
      ((existsUnique_marker_iff h₀ hv₀ s (hU₀ (i := i))).1 (hM.marker _ ha s))
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      obtain ⟨hc, hco⟩ := hcross h3 h4
      exact ⟨hc.1 h1, (hco h1).1.1 h2, h3, h4, ((hco h1).2).symm.trans h5⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      obtain ⟨hc, hco⟩ := hcross h3 h4
      exact ⟨hc.2 h1, (hco (hc.2 h1)).1.2 h2, h3, h4, ((hco (hc.2 h1)).2).trans h5⟩

end Reidemeister
