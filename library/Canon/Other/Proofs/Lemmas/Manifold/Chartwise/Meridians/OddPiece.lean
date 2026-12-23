import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Meridians.PlaneCircles
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Meridians.SideMeridians

/-!
# A piece of the surface with every side once

Cut a surface along all its slice circles. Modulo two the sides of a piece with a given edge and
side count evenly with those of each other edge and side, and over all pieces the sides of an edge
count oddly. So some piece has sides of every edge and side with odd exponents; in the planar
model of an odd cut system they have one end each, and all other sides of the piece none.

## Main results

* `Canon.GraphThickening.SliceCircles.isLoopClass_push_rest`,
  `Canon.GraphThickening.SliceCircles.isLoopClass_push_end`: a side pushed is a meridian's power;
* `Canon.GraphThickening.SliceCircles.exists_oddPiece`: the piece.
-/

noncomputable section

open Set Function Topology
open scoped Manifold unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → cls

namespace Canon

open AxisPunctures

namespace GraphThickening

variable {X : Type} [TopologicalSpace X] {T : GraphThickening X} {S : ClosedOrientedManifold 2}
  {p : C(S.carrier, T.shell)} {E : Finset (Fin T.edgeCount)}

namespace SliceCircles

variable (C : SliceCircles p E) {n : ℕ} {u : Fin E.card → Fin C.count}
  (M : PlanarModel (fun k => C.band (u k)) n)

/-- The push on a part of the plane off the cores. -/
def pushPlane {Y : Set ℂ} (hY : Y ⊆ M.planeCompl) :
    C(Y, T.cutShell (E : Set (Fin T.edgeCount))) :=
  C.push.comp (M.pieceMap.comp (setInclusion hY))

/-- A class of the edge of a further band on a side pushed is one of the power of the meridian. -/
theorem isLoopClass_push_rest {Y : Set ℂ} (hY : Y ⊆ M.planeCompl) {y : Y}
    (c : {c // c ∉ range u}) {s : Bool} {v : ℝ} (hv : 0 < coreSide s * v)
    {h : ∀ t, M.restBand c (t, v) ∈ Y} {a : FundamentalGroup Y y}
    (ha : IsLoopClass a
      (cls (edgeLoop (M.isAnnularBand_restBand C.isAnnularBand C.disjoint c) v h))) :
    IsLoopClass (FundamentalGroup.map (C.pushPlane M hY) y a) (FundamentalGroup.toPath
      (FundamentalGroup.fromPath (T.sideMeridian E ((C.label c).1, s)) ^ C.exponent c s)) := by
  have h1 : IsLoopClass (FundamentalGroup.map (M.pieceMap.comp (setInclusion hY)) y a)
      (cls (coreEdge C.isAnnularBand C.disjoint c.1 (right_ne_zero_of_mul hv.ne'))) :=
    (ha.map (M.pieceMap.comp (setInclusion hY))).congr
      (.inl fun t => Subtype.ext (M.toFun_restBand C.disjoint c ((t : ℝ), v)).symm)
  have h2 := isLoopClass_coreEdge_height C.isAnnularBand C.disjoint hv
    (v := coreSide s) (by simp [coreSide_mul_self]) h1
  refine (C.exists_exponent c s).choose_spec.1 _ _ ?_
  have h3 := h2.map C.push
  induction a using Path.Homotopic.Quotient.ind with | mk a => ?_
  exact h3

/-- A class of a small circle at an end of the cut system pushed is one of the power of the
meridian. -/
theorem isLoopClass_push_end {Y : Set ℂ} (hY : Y ⊆ M.planeCompl) {y : Y}
    (k : Fin E.card × Bool) {r : ℝ} (hr : 0 < r) (hr' : r < M.radius)
    {h : ∀ t, endPoint (M.endEquiv k) r t ∈ Y} {a : FundamentalGroup Y y}
    (ha : IsLoopClass a (cls (endLoop (M.endEquiv k) r h))) :
    IsLoopClass (FundamentalGroup.map (C.pushPlane M hY) y a) (FundamentalGroup.toPath
      (FundamentalGroup.fromPath (T.sideMeridian E ((C.label (u k.1)).1, k.2)) ^
        C.exponent (u k.1) k.2)) := by
  have hv : 0 < coreSide k.2 * (coreSide k.2 * r) := by
    rwa [← mul_assoc, coreSide_mul_self, one_mul]
  have hM := M.toFun_endPoint_eq k hr hr'
  have h1 : IsLoopClass (FundamentalGroup.map (M.pieceMap.comp (setInclusion hY)) y a)
      (cls (coreEdge C.isAnnularBand C.disjoint (u k.1) (right_ne_zero_of_mul hv.ne'))) := by
    refine (ha.map (M.pieceMap.comp (setInclusion hY))).congr ?_
    rcases Int.units_eq_one_or (M.sign k) with hs | hs
    · exact .inl fun t => Subtype.ext (by
        change C.band (u k.1) ((t : ℝ), _) = M.toFun (endPoint _ r (t : ℝ))
        rw [hM]; simp [hs])
    · exact .inr fun t => Subtype.ext (by
        change C.band (u k.1) ((t : ℝ), _) = M.toFun (endPoint _ r ((unitInterval.symm t : I) : ℝ))
        rw [hM, unitInterval.coe_symm_eq, hs,
          ← (C.isAnnularBand (u k.1)).periodic ((((-1 : ℤˣ) : ℤ) : ℝ) * (1 - (t : ℝ))) _]
        simp)
  have h2 := isLoopClass_coreEdge_height C.isAnnularBand C.disjoint hv
    (v := coreSide k.2) (by simp [coreSide_mul_self]) h1
  refine (C.exists_exponent (u k.1) k.2).choose_spec.1 _ _ ?_
  have h3 := h2.map C.push
  induction a using Path.Homotopic.Quotient.ind with | mk a => ?_
  exact h3

variable [ConnectedSpace S.carrier]

/-- Modulo two the sides of the cut system beyond a side are those of its edge as often as the
exponent says. -/
theorem card_sideEnds_filter (hu : Injective u) (hc : IsConnected (coreCompl fun k => C.band (u k)))
    (hlab : Bijective fun k => C.label (u k)) (hodd : ∀ k s, Odd (C.exponent (u k) s))
    (hmodel : T.HasHoleModel (T.cutShell (E : Set (Fin T.edgeCount))) fun e => e.1 ∈ E)
    (hp : ∀ x, Bijective (FundamentalGroup.map p x))
    (hS : homTwoCard S.carrier = 2 ^ (2 * E.card)) (hn : n + 1 = 2 * E.card)
    (c : Fin C.count) (s : Bool) (k : Fin E.card) :
    (((M.sideEnds c s).filter fun k' => k'.1 = k).card : ZMod 2) =
      if C.label (u k) = C.label c then (C.exponent c s : ZMod 2) else 0 := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_shell hmodel.1)
  have hA : ∀ a : Multiplicative (ZMod 2), a * a = 1 := by decide
  let x : S.carrier := Classical.arbitrary _
  let f : FundamentalGroup S.carrier x ≃* FundamentalGroup T.shell (p x) :=
    MulEquiv.ofBijective _ (hp x)
  choose a ha using fun c => exists_isLoopClass x (cls (bandEdge (C.isAnnularBand c) 0))
  obtain ⟨ψ, hψ⟩ := exists_homTwo_coreValues (e := fun k => C.band (u k))
    (fun k => C.isAnnularBand _) (fun k l h => C.disjoint (hu.ne h)) hc hS hn x k
  have hψu : ∀ k', ψ (a (u k')) = Multiplicative.ofAdd (if k' = k then (1 : ZMod 2) else 0) :=
    fun k' => by rw [hψ k' _ (ha (u k'))]; split <;> rfl
  obtain ⟨k', hk'⟩ := hlab.2 (C.label c)
  simp only at hk'
  obtain ⟨z, hz⟩ := exists_isLoopClass (p x) ((T.sideMeridian E ((C.label c).1, true)).map
    (setInclusion (B := T.shell) sdiff_subset))
  have hval : ∀ c' s', C.label c' = C.label c →
      ψ (a c') = ψ (f.symm z) ^ C.exponent c' s' := fun c' s' hc' => by
    have h := C.map_eq_zpow_exponent hA (ψ.comp f.symm.toMonoidHom) c' s' (ha c') (b := true)
      (z := z) (hc' ▸ isEndClass_of_isLoopClass hz)
    exact (congrArg ψ (f.symm_apply_apply (a c'))).symm.trans h
  have hzv : ψ (f.symm z) = Multiplicative.ofAdd (if k' = k then (1 : ZMod 2) else 0) := by
    have h := hval (u k') s hk'
    obtain ⟨m, hm⟩ := hodd k' s
    rw [hψu, hm, zpow_add, two_mul, zpow_add, hA, one_mul, zpow_one] at h
    exact h.symm
  have h := (hval c s rfl).symm.trans
    (M.map_core_eq_prod_sideEnds C.isAnnularBand C.disjoint hu hc hA ψ ha c s)
  simp only [hzv, hψu, ← ofAdd_sum, ← ofAdd_zsmul] at h
  rw [Finset.sum_boole] at h
  rw [← Multiplicative.ofAdd.injective h, zsmul_eq_mul]
  simp [hlab.1.eq_iff (a := k) (b := k') , ← hk', eq_comm (a := k')]

/-- The sides of an edge and side in a part of the plane, each as often as its exponent says,
modulo two. -/
def sideCount (Y : Set ℂ) (e : E × Bool) : ZMod 2 :=
  open Classical in ∑ q : Fin C.count × Bool,
    if M.invFun (C.band q.1 (0, coreSide q.2)) ∈ Y ∧ (C.label q.1, q.2) = e then
      (C.exponent q.1 q.2 : ZMod 2) else 0

omit [ConnectedSpace S.carrier] in
/-- In a piece the sides of any two edges and sides count evenly. -/
theorem sideCount_add_eq_zero (hu : Injective u)
    (hmodel : T.HasHoleModel (T.cutShell (E : Set (Fin T.edgeCount))) fun e => e.1 ∈ E) {y : ℂ}
    (hy : y ∈ M.planeCompl) (e e' : E × Bool) :
    C.sideCount M (connectedComponentIn M.planeCompl y) e +
      C.sideCount M (connectedComponentIn M.planeCompl y) e' = 0 := by
  classical
  have hA : ∀ a : Multiplicative (ZMod 2), a * a = 1 := by decide
  set P : Fin C.count → Bool → ℂ := fun c s => M.invFun (C.band c (0, coreSide s))
  set Y := connectedComponentIn M.planeCompl y
  have hYsub : Y ⊆ M.planeCompl := connectedComponentIn_subset _ _
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Y, Y = connectedComponentIn M.planeCompl y₀ :=
    ⟨⟨y, mem_connectedComponentIn hy⟩, rfl⟩
  obtain ⟨ψ, hψ⟩ := exists_cutShellHom hmodel (C.pushPlane M hYsub y₀) (e.1.1, e.2) (e'.1.1, e'.2)
    e.1.2 e'.1.2
  let φ := ψ.comp (FundamentalGroup.map (C.pushPlane M hYsub) y₀)
  have := isPathConnected_iff_pathConnectedSpace.1 hmodel.1
  have hval : ∀ {c : Fin C.count} {s : Bool} {z : FundamentalGroup Y y₀},
      IsLoopClass (FundamentalGroup.map (C.pushPlane M hYsub) y₀ z) (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (T.sideMeridian E ((C.label c).1, s)) ^ C.exponent c s)) →
      φ z = Multiplicative.ofAdd ((C.exponent c s : ZMod 2) *
        ((if (C.label c, s) = e then 1 else 0) + if (C.label c, s) = e' then 1 else 0)) := by
    intro c s z hz
    obtain ⟨w, hw⟩ := exists_isLoopClass (C.pushPlane M hYsub y₀)
      (T.sideMeridian E ((C.label c).1, s))
    change ψ _ = _
    rw [hz.hom_eq hA (hw.zpow _) ψ, map_zpow,
      hψ _ w (C.label c).2 ⟨fun t => meridian_side_mem_cutShell s t, hw⟩, ← ofAdd_zsmul,
      zsmul_eq_mul]
    congr 3 <;> simp [Prod.ext_iff]
  have hB := M.isAnnularBand_restBand C.isAnnularBand C.disjoint
  have hnB := M.range_restBand_subset C.disjoint
  have : PathConnectedSpace Y := isPathConnected_iff_pathConnectedSpace.1
    ((isOpen_complement_inter_coreCompl hB).connectedComponentIn.isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 hy) : IsPathConnected Y)
  have hend : ∀ k : Fin E.card × Bool, IsEndIn Y (M.endEquiv k) ↔ P (u k.1) k.2 ∈ Y := fun k =>
    M.isEndIn_connectedComponentIn_iff (fun i => C.isAnnularBand (u i))
      (fun i i' h => C.disjoint (hu.ne h)) k fun q hq => M.mapsTo_coreCompl C.disjoint
        (apply_mem_coreCompl C.isAnnularBand C.disjoint _ (right_ne_zero_of_mul hq.ne'))
  have hrad : ∀ k : Fin E.card × Bool, ∃ r, 0 < r ∧ r < M.radius ∧ (IsEndIn Y (M.endEquiv k) →
      ∀ r' ∈ Ioc 0 r, ∀ t, endPoint (M.endEquiv k) r' t ∈ Y) := fun k => by
    by_cases h : IsEndIn Y (M.endEquiv k)
    · obtain ⟨r, hr, hY⟩ := h
      exact ⟨min r (M.radius / 2), lt_min hr (half_pos M.radius_pos),
        (min_le_right _ _).trans_lt (half_lt_self M.radius_pos),
        fun _ r' hr' => hY r' ⟨hr'.1, hr'.2.trans (min_le_left _ _)⟩⟩
    · exact ⟨_, half_pos M.radius_pos, half_lt_self M.radius_pos, fun h' => absurd h' h⟩
  choose r hr hr2 hrY using hrad
  have hside : ∀ {q : {c // c ∉ range u} × Bool}, P q.1 q.2 ∈ Y →
      ∀ t, M.restBand q.1 (t, coreSide q.2) ∈ Y := fun h t =>
    apply_mem_component hB (M.disjoint_restBand C.disjoint) hnB h t (by simp [coreSide_mul_self])
  have ha : ∀ q : {c // c ∉ range u} × Bool, ∃ a : FundamentalGroup Y y₀, ∀ h : P q.1 q.2 ∈ Y,
      IsLoopClass a (cls (edgeLoop (hB q.1) (coreSide q.2) (hside h))) := fun q => by
    by_cases h : P q.1 q.2 ∈ Y
    · obtain ⟨a, ha⟩ := exists_isLoopClass y₀ (cls (edgeLoop (hB q.1) (coreSide q.2) (hside h)))
      exact ⟨a, fun _ => ha⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  have hz : ∀ k : Fin E.card × Bool, ∃ a : FundamentalGroup Y y₀, ∀ h : IsEndIn Y (M.endEquiv k),
      IsLoopClass a (cls (endLoop (M.endEquiv k) (r k) (hrY k h _ ⟨hr k, le_rfl⟩))) := fun k => by
    by_cases h : IsEndIn Y (M.endEquiv k)
    · obtain ⟨a, ha⟩ := exists_isLoopClass y₀
        (cls (endLoop (M.endEquiv k) (r k) (hrY k h _ ⟨hr k, le_rfl⟩)))
      exact ⟨a, fun _ => ha⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose a ha using ha
  choose z hz using hz
  have key := prod_sides_mul_prod_ends_eq_one hB (M.disjoint_restBand C.disjoint) hnB hy₀ hA φ
    (S := Finset.univ.filter fun q => P q.1 q.2 ∈ Y) (fun q => by simp [P, PlanarModel.restBand])
    (L := (Finset.univ.filter fun k => P (u k.1) k.2 ∈ Y).map M.endEquiv.toEmbedding)
    (fun l => by obtain ⟨k, rfl⟩ := M.endEquiv.surjective l; simp [hend k])
    (a := a) (c := fun l => z (M.endEquiv.symm l))
    (fun q hq => ⟨coreSide q.2, hside (Finset.mem_filter.1 hq).2, by simp [coreSide_mul_self],
      ha q (Finset.mem_filter.1 hq).2⟩)
    (fun l hl => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hl
      have hk' := (hend k).2 (Finset.mem_filter.1 hk).2
      refine ⟨r k, hr k, hrY k hk', ?_⟩
      simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
      exact hz k hk')
  simp only [Finset.prod_map, Equiv.coe_toEmbedding, Equiv.symm_apply_apply] at key
  rw [Finset.prod_congr rfl fun q hq =>
      hval (C.isLoopClass_push_rest M hYsub q.1 (s := q.2) (v := coreSide q.2)
        (by simp [coreSide_mul_self])
        (ha q (Finset.mem_filter.1 hq).2)),
    Finset.prod_congr rfl fun k hk =>
      hval (C.isLoopClass_push_end M hYsub k (hr k) (hr2 k)
        (hz k ((hend k).2 (Finset.mem_filter.1 hk).2))),
    ← ofAdd_sum, ← ofAdd_sum, ← ofAdd_add, ofAdd_eq_one, Finset.sum_filter, Finset.sum_filter,
    Fintype.sum_prod_type, Fintype.sum_prod_type] at key
  let G : Fin C.count → Bool → ZMod 2 := fun c s => if P c s ∈ Y then (C.exponent c s : ZMod 2) *
    ((if (C.label c, s) = e then 1 else 0) + if (C.label c, s) = e' then 1 else 0) else 0
  have hG : C.sideCount M Y e + C.sideCount M Y e' = ∑ c, ∑ s, G c s := by
    rw [sideCount, sideCount, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun s _ => ?_
    by_cases h : P c s ∈ Y
    · simp only [G, if_pos h, mul_add, mul_ite, mul_one, mul_zero, and_iff_right h, P]
    · simp only [G, if_neg h]
      rw [if_neg fun h' => h h'.1, if_neg fun h' => h h'.1, add_zero]
  rw [hG, ← Fintype.sum_subtype_add_sum_subtype (fun c => c ∉ range u), ← key]
  congr 1
  refine (Fintype.sum_equiv ((Equiv.ofInjective u hu).trans
    (Equiv.subtypeEquivRight fun c => not_not.symm)) _ _ fun k => ?_).symm
  rfl

/-- Some piece has a side over each edge and side with one end, and no end beyond its other
sides. -/
theorem exists_oddPiece (hu : Injective u) (hc : IsConnected (coreCompl fun k => C.band (u k)))
    (hlab : Bijective fun k => C.label (u k)) (hodd : ∀ k s, Odd (C.exponent (u k) s))
    (hmodel : T.HasHoleModel (T.cutShell (E : Set (Fin T.edgeCount))) fun e => e.1 ∈ E)
    (hp : ∀ x, Bijective (FundamentalGroup.map p x))
    (hS : homTwoCard S.carrier = 2 ^ (2 * E.card)) (hn : n + 1 = 2 * E.card) (hE : 0 < E.card) :
    ∃ y ∈ M.planeCompl, ∃ (item : E × Bool → Fin C.count) (j : E × Bool → Fin E.card × Bool),
      Bijective j ∧ (∀ e, M.invFun (C.band (item e) (0, coreSide e.2)) ∈
          connectedComponentIn M.planeCompl y ∧ M.sideEnds (item e) e.2 = {j e} ∧
          C.label (item e) = e.1 ∧ C.label (u (j e).1) = e.1) ∧
      ∀ c s, M.invFun (C.band c (0, coreSide s)) ∈ connectedComponentIn M.planeCompl y →
        (∃ e : E × Bool, c = item e ∧ s = e.2) ∨ M.sideEnds c s = ∅ := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have hcard := card_sideEnds_filter C M hu hc hlab hodd hmodel hp hS hn
  have hA : ∀ a : Multiplicative (ZMod 2), a * a = 1 := by decide
  set P : Fin C.count → Bool → ℂ := fun c s => M.invFun (C.band c (0, coreSide s))
  have hP : ∀ c s, P c s ∈ M.planeCompl := fun c s =>
    M.mapsTo_coreCompl C.disjoint (apply_mem_coreCompl C.isAnnularBand C.disjoint c
      (coreSide_ne_zero s))
  let F : Set ℂ → E × Bool → ZMod 2 := fun Y e => C.sideCount M Y e
  -- the sides of an edge count oddly
  obtain ⟨i₀⟩ : Nonempty E := Fintype.card_pos_iff.1 (by simpa using hE)
  have hodd' : (∑ c, if C.label c = i₀ then (C.exponent c true : ZMod 2) else 0) ≠ 0 := by
    intro h0
    obtain ⟨γ, hγ⟩ := exists_dual_loops hmodel.1 p (hp (Classical.arbitrary S.carrier))
    obtain ⟨k₀, hk₀⟩ := hlab.2 i₀
    simp only at hk₀
    have hdeg : ∀ c, C.label c = i₀ →
        (bandDegree (C.isAnnularBand c) (Classical.arbitrary _) (γ i₀) : ZMod 2) =
          (C.exponent c true : ZMod 2) *
            bandDegree (C.isAnnularBand (u k₀)) (Classical.arbitrary _) (γ i₀) := fun c hci => by
      rw [M.bandDegree_eq_sum_sideEnds C.isAnnularBand C.disjoint hu c true,
        ← Finset.sum_fiberwise (M.sideEnds c true) Prod.fst,
        Finset.sum_eq_single k₀ (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ k₀) h)]
      · rw [Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2],
          Finset.sum_const, nsmul_eq_mul, hcard, if_pos (hk₀.trans hci.symm)]
      · rw [Finset.sum_congr rfl fun k' hk' => by rw [(Finset.mem_filter.1 hk').2],
          Finset.sum_const, nsmul_eq_mul, hcard,
          if_neg fun h => hk (hlab.1 (h.trans (hci.trans hk₀.symm))), zero_mul]
    have h1 := congrArg (fun m : Multiplicative ℤ => ((Multiplicative.toAdd m : ℤ) : ZMod 2))
      ((C.degree i₀ _ (γ i₀)).symm.trans (hγ i₀ i₀))
    simp only [toAdd_prod, toAdd_ofAdd, if_true, Int.cast_sum, Int.cast_one, Finset.sum_filter]
      at h1
    rw [show (∑ c, _) = (∑ c, if C.label c = i₀ then (C.exponent c true : ZMod 2) else 0) *
      bandDegree (C.isAnnularBand (u k₀)) (Classical.arbitrary _) (γ i₀) from ?_, h0, zero_mul]
      at h1
    · exact zero_ne_one h1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      split
      · exact hdeg c ‹_›
      · simp
  -- so some piece has an odd count
  obtain ⟨Y, hYmem, hY⟩ : ∃ Y ∈ Finset.univ.image
      (fun c => connectedComponentIn M.planeCompl (P c true)), F Y (i₀, true) ≠ 0 := by
    refine Finset.exists_ne_zero_of_sum_ne_zero fun h => hodd' ?_
    refine Eq.trans ?_ h
    simp only [F, sideCount]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_bool, Finset.sum_eq_single (connectedComponentIn M.planeCompl (P c true))]
    · have := mem_connectedComponentIn (hP c true)
      simp only [P] at this ⊢
      simp [this]
    · intro Y hY hne
      obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hY
      exact if_neg fun h => hne (connectedComponentIn_eq h.1)
    · simp
  obtain ⟨c₀, -, rfl⟩ := Finset.mem_image.1 hYmem
  set y := P c₀ true
  have hy : y ∈ M.planeCompl := hP _ _
  set Y := connectedComponentIn M.planeCompl y
  have hYsub : Y ⊆ M.planeCompl := connectedComponentIn_subset _ _
  -- in it all counts are odd
  have hrel : ∀ e e' : E × Bool, F Y e + F Y e' = 0 := by
    intro e e'
    exact C.sideCount_add_eq_zero M hu hmodel hy e e'
  have hall : ∀ e, F Y e ≠ 0 := fun e h => hY (by simpa [h] using hrel (i₀, true) e)
  have hitem : ∀ e : E × Bool, ∃ c, P c e.2 ∈ Y ∧ C.label c = e.1 ∧
      (C.exponent c e.2 : ZMod 2) ≠ 0 := fun e => by
    obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hall e)
    obtain ⟨hqY, h⟩ : (P q.1 q.2 ∈ Y ∧ (C.label q.1, q.2) = e) ∧
        (C.exponent q.1 q.2 : ZMod 2) ≠ 0 := by simpa [F, sideCount, P, and_assoc] using hq
    exact ⟨q.1, by rw [← hqY.2]; exact hqY.1, congrArg Prod.fst hqY.2,
      by rw [← congrArg Prod.snd hqY.2]; exact h⟩
  choose item hitY hitl hite using hitem
  have hj : ∀ e : E × Bool, ∃ k, k ∈ M.sideEnds (item e) e.2 ∧ C.label (u k.1) = e.1 := fun e => by
    obtain ⟨k₀, hk₀⟩ := hlab.2 e.1
    simp only at hk₀
    by_contra! h
    have := hcard (item e) e.2 k₀
    rw [if_pos (hk₀.trans (hitl e).symm), Finset.filter_eq_empty_iff.2 fun k hk (hk' : k.1 = k₀) =>
      h k hk (hk' ▸ hk₀)] at this
    exact hite e (by simpa using this.symm)
  choose j hjm hjl using hj
  have hne : ∀ {e e' : E × Bool}, e ≠ e' → (item e, e.2) ≠ (item e', e'.2) := fun {e e'} h h' =>
    h (Prod.ext ((hitl e).symm.trans ((congrArg C.label (Prod.ext_iff.1 h').1).trans (hitl e')))
      (Prod.ext_iff.1 h').2)
  have hdis := fun {c c' : Fin C.count} {s s' : Bool} => M.disjoint_sideEnds C.isAnnularBand
    C.disjoint hu (y := y) (c := c) (c' := c') (s := s) (s' := s')
  have hjinj : Injective j := fun e e' h => by
    by_contra hee
    exact Finset.disjoint_left.1 (hdis (hne hee) (hitY e) (hitY e')) (hjm e) (h ▸ hjm e')
  have hbij : Bijective j := (Fintype.bijective_iff_injective_and_card j).2 ⟨hjinj, by simp⟩
  have hown : ∀ c s, P c s ∈ Y → ∀ k ∈ M.sideEnds c s, ∃ e, j e = k ∧ c = item e ∧ s = e.2 :=
    fun c s h k hk => by
      obtain ⟨e, rfl⟩ := hbij.2 k
      refine ⟨e, rfl, ?_⟩
      by_contra hne'
      exact Finset.disjoint_left.1 (hdis (fun h' => hne' (Prod.ext_iff.1 h')) h (hitY e)) hk (hjm e)
  refine ⟨y, hy, item, j, hbij, fun e => ⟨hitY e, ?_, hitl e, hjl e⟩, fun c s h => ?_⟩
  · refine Finset.eq_singleton_iff_unique_mem.2 ⟨hjm e, fun k hk => ?_⟩
    obtain ⟨e', rfl, h1, h2⟩ := hown _ _ (hitY e) k hk
    rw [show e' = e from by_contra fun h => hne h (Prod.ext h1.symm h2.symm)]
  · rcases (M.sideEnds c s).eq_empty_or_nonempty with h0 | ⟨k, hk⟩
    · exact .inr h0
    · obtain ⟨e, -, h1⟩ := hown c s h k hk
      exact .inl ⟨e, h1⟩

end SliceCircles

end GraphThickening

end Canon
