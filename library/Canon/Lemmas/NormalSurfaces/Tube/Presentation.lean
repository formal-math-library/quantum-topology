/-
Two polygons of a surface replaced by a tube.
-/
import Canon.Lemmas.NormalSurfaces.Tube.Cut

/-!
# A tube in place of two polygons

When a set consists of the polygons of a presentation but two, and of a tube whose two ends run
round the boundaries of these two, it is presented by those polygons and the tube cut along a
seam.  The vertices are the same, there is one edge more and one polygon less.

## Main results

* `NormalSurfaces.exists_presentation_tube`: the presentation of the set with the tube.
-/

open Set Metric Surface

namespace NormalSurfaces

variable {X : Type*} [TopologicalSpace X] {ι : Type} {U V : Set X}

namespace TubeCut

variable {P : PolygonPresentation U ι} {i j : ι} (T : TubeCut P i j V)

/-- An inner point of a polygon shares its image with no other. -/
private theorem interior_inj (c : TubePolygon i j) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (c' : TubePolygon i j) {z' : ℂ} (hz' : z' ∈ closedBall (0 : ℂ) 1)
    (e : T.raw c' z' = T.raw c z) : c' = c ∧ z' = z := by
  have hzc := ball_subset_closedBall hz
  rcases c with k | u <;> rcases c' with k' | u'
  · obtain ⟨h, h'⟩ := P.interior_inj k.1 z hz k'.1 z' hz' (Subtype.ext e)
    exact ⟨congrArg Sum.inl (Subtype.ext h), h'⟩
  · refine absurd e ?_
    intro e
    rcases T.im_cases (T.hfm hz') with ⟨t, ht, hp⟩ | ⟨t, ht, hp⟩ | hint
    · have e' : (P.map i _ : X) = P.map k.1 z := (hp ▸ T.hbot t ht).symm.trans e
      exact k.2.1 (P.interior_inj k.1 z hz i _ (rim_mem_closedBall _ _) (Subtype.ext e')).1.symm
    · have e' : (P.map j _ : X) = P.map k.1 z := (hp ▸ T.htop t ht).symm.trans e
      exact k.2.2 (P.interior_inj k.1 z hz j _ (rim_mem_closedBall _ _) (Subtype.ext e')).1.symm
    · exact (T.hmid _ (T.hfm hz') hint).2 k.1 k.2.1 k.2.2 z hzc e.symm
  all_goals
    have hpz : T.f z ∉ frontier tubeStrip := fun h =>
      (mem_ball_zero_iff.1 hz).ne ((T.hfr z hzc).1 h)
    rw [mem_frontier_tubeStrip_iff, not_and] at hpz
    have hne := hpz (T.hfm hzc)
    simp only [not_or] at hne
    have hint : (T.f z).im ∈ Ioo (0 : ℝ) 3 :=
      ⟨(T.hfm hzc).2.1.lt_of_ne' hne.2.2.1, (T.hfm hzc).2.2.lt_of_ne hne.2.2.2⟩
  · exact absurd e ((T.hmid _ (T.hfm hzc) hint).2 k'.1 k'.2.1 k'.2.2 z' hz')
  · obtain ⟨h1, h2⟩ := (T.hmid _ (T.hfm hzc) hint).1 _ (T.hfm hz') e
    refine ⟨rfl, ?_⟩
    rw [← T.hgf z' hz', ← T.hgf z hzc, Complex.ext (h2.resolve_right fun h =>
      h.1.elim hne.1 hne.2.1) h1]

/-- Glued sides have one image. -/
private theorem exists_pt_partner (m : Σ c, Fin (tubeSides P i j c)) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : ∃ u ∈ Ioo (0 : ℝ) 1, T.pt (T.partner m) u = T.pt m t := by
  have ht' := Ioo_subset_Icc_self ht
  rcases hm : T.origin m with s | c
  · have hs : T.origin (T.partner m) = Sum.inl (P.partner s) := by rw [T.origin_partner, hm]; rfl
    refine ⟨turnParam (T.turn (T.partner m)) (turnParam (P.flipped s) (turnParam (T.turn m) t)),
      turnParam_mem_Ioo.2 (turnParam_mem_Ioo.2 (turnParam_mem_Ioo.2 ht)), ?_⟩
    rw [T.pt_of_inl hs (turnParam_mem_Icc.2 (turnParam_mem_Icc.2 (turnParam_mem_Icc.2 ht'))),
      turnParam_self, T.pt_of_inl hm ht', P.point_partner s (turnParam_mem_Icc.2 ht')]
  · have hs : T.origin (T.partner m) = Sum.inr (!c) := by rw [T.origin_partner, hm]; rfl
    refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    have ht1 : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [(T.pt_of_inr hs ht1).2.2, (T.pt_of_inr hm ht').2.2]
    cases c
    · simp only [turnParam, Bool.not_false, if_true, Bool.false_eq_true, if_false, sub_sub_cancel]
      exact (T.hseam _ ⟨by linarith [ht.1], by linarith [ht.2]⟩).symm
    · simp only [turnParam, Bool.not_true, if_true, Bool.false_eq_true, if_false]
      exact T.hseam _ ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- An open side shares its image with its partner only. -/
private theorem side_inj (m : Σ c, Fin (tubeSides P i j c)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (c : TubePolygon i j) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (e : T.raw c z = T.pt m t) :
    (c = m.1 ∧ z = rim (tubeSides P i j m.1) (m.2 + t)) ∨
      (c = (T.partner m).1 ∧ ∃ u ∈ Ioo (0 : ℝ) 1,
        z = rim (tubeSides P i j (T.partner m).1) ((T.partner m).2 + u)) := by
  have ht' := Ioo_subset_Icc_self ht
  rcases hm : T.origin m with s | b'
  · rw [T.pt_of_inl hm ht'] at e
    obtain ⟨m', r', σ', hm', hor, rfl, rfl⟩ :=
      T.exists_side_of_raw_eq s (turnParam_mem_Ioo.2 ht) c hz e
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain rfl : m' = m := T.origin_bijective.1 (hm'.trans hm.symm)
      exact Or.inl ⟨rfl, by rw [turnParam_self]⟩
    · obtain rfl : m' = T.partner m :=
        T.origin_bijective.1 (by rw [T.origin_partner, hm, hm']; rfl)
      exact Or.inr ⟨rfl, _, turnParam_mem_Ioo.2 (turnParam_mem_Ioo.2
        (turnParam_mem_Ioo.2 ht)), rfl⟩
  · obtain ⟨hm1, hfm', hval'⟩ := T.pt_of_inr hm ht'
    set p : ℂ := ⟨if b' then 0 else 1, 3 * turnParam b' t⟩
    have htI := turnParam_mem_Ioo (b := b').2 ht
    have hp : p ∈ tubeStrip := hfm' ▸ T.hfm (rim_mem_closedBall _ _)
    have hint : p.im ∈ Ioo (0 : ℝ) 3 := ⟨by simp only [p]; linarith [htI.1],
      by simp only [p]; linarith [htI.2]⟩
    rw [hval'] at e
    rcases c with k | u
    · exact absurd e ((T.hmid p hp hint).2 k.1 k.2.1 k.2.2 z hz)
    obtain ⟨h1, h2⟩ := (T.hmid p hp hint).1 _ (T.hfm hz) e
    have hm2 : T.origin (T.partner m) = Sum.inr (!b') := by rw [T.origin_partner, hm]; rfl
    have hre : (T.f z).re = 0 ∨ (T.f z).re = 1 := by
      rcases h2 with h2 | h2
      · rw [h2]; cases b' <;> simp [p]
      · exact h2.2
    have hcase : (T.f z).re = p.re ∨ (T.f z).re = if (!b') then 0 else 1 := by
      cases b' <;> simp [p] <;> tauto
    rcases hcase with h | h
    · refine Or.inl ⟨hm1.symm, ?_⟩
      have hE : T.f z = p := Complex.ext h h1
      rw [← T.hgf z hz, hE, ← hfm', T.hgf _ (rim_mem_closedBall _ _)]
      obtain ⟨mc, mx⟩ := m
      obtain rfl : mc = Sum.inr () := hm1
      rfl
    · obtain ⟨hm1', hf2, -⟩ := T.pt_of_inr hm2 (t := 1 - t)
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine Or.inr ⟨hm1'.symm, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      have hE : T.f z =
          T.f (rim (P.sides i + 1 + (P.sides j + 1)) ((T.partner m).2 + (1 - t))) := by
        rw [hf2]
        refine Complex.ext h ?_
        rw [h1]
        cases b' <;> simp [p, turnParam]
      rw [← T.hgf z hz, hE, T.hgf _ (rim_mem_closedBall _ _)]
      generalize T.partner m = m₂ at hm1' ⊢
      obtain ⟨mc, mx⟩ := m₂
      obtain rfl : mc = Sum.inr () := hm1'
      rfl

/-- The new polygons have the old corners. -/
private theorem image_corners :
    Subtype.val '' range (fun m : Σ c, Fin (tubeSides P i j c) =>
        T.map m.1 (rim (tubeSides P i j m.1) (m.2 + (0 : ℝ)))) =
      Subtype.val '' P.vertexSet := by
  have hstart : ∀ m : Σ c, Fin (tubeSides P i j c),
      (T.map m.1 (rim (tubeSides P i j m.1) (m.2 + (0 : ℝ))) : X) = T.pt m 0 := fun m =>
    T.coe_map _ (rim_mem_closedBall _ _)
  ext y
  constructor
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    dsimp only
    rw [hstart]
    rcases hm : T.origin m with s | c
    · rw [T.pt_of_inl hm (left_mem_Icc.2 zero_le_one)]
      refine mem_image_of_mem _ ?_
      cases T.turn m <;> simp [turnParam, P.point_zero_mem, P.point_one_mem]
    · rw [(T.pt_of_inr hm (left_mem_Icc.2 zero_le_one)).2.2]
      cases c
      · refine ⟨_, P.point_zero_mem ⟨i, T.li⟩, ?_⟩
        simp only [turnParam, Bool.false_eq_true, if_false, mul_zero]
        rw [← T.hv1, T.hbot 1 (right_mem_Icc.2 zero_le_one), PolygonPresentation.point]
        congr 2
        refine (rim_eq_rim_iff (Fin.pos T.li).ne').2 ⟨if T.ei then 0 else -1, ?_⟩
        cases T.ei <;> simp [turnParam]
      · refine ⟨_, P.point_zero_mem ⟨j, T.lj⟩, ?_⟩
        simp only [turnParam, if_true, sub_zero, mul_one]
        rw [← T.hw0, T.htop 0 (left_mem_Icc.2 zero_le_one), PolygonPresentation.point]
        congr 2
        refine (rim_eq_rim_iff (Fin.pos T.lj).ne').2 ⟨if T.ej then -1 else 0, ?_⟩
        cases T.ej <;> simp [turnParam, T.hw0]
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    obtain ⟨m, hm⟩ := T.origin_bijective.2 (Sum.inl s)
    have h := T.pt_of_inl hm (t := turnParam (T.turn m) 0)
      (turnParam_mem_Icc.2 (left_mem_Icc.2 zero_le_one))
    rw [turnParam_self] at h
    dsimp only
    rw [← h]
    cases T.turn m
    · refine ⟨_, ⟨m, rfl⟩, ?_⟩
      rw [hstart]
      simp [turnParam]
    · refine ⟨_, ⟨⟨m.1, ⟨((m.2 : ℕ) + 1) % tubeSides P i j m.1,
        Nat.mod_lt _ (Fin.pos m.2)⟩⟩, rfl⟩, ?_⟩
      rw [hstart]
      simp only [pt, turnParam, if_true, sub_zero]
      rw [rim_mod_add (Fin.pos m.2).ne', Nat.cast_add, Nat.cast_one, add_zero]

/-- A polygon joined to the tube comes from one joined to one of the two. -/
private theorem joined_of_reflTransGen {Q : PolygonPresentation V (TubePolygon i j)}
    (hQ : ∀ c c', Q.Adjacent c c' ↔
      ∃ m : Σ c, Fin (tubeSides P i j c), m.1 = c ∧ (T.partner m).1 = c')
    {c : TubePolygon i j} (hc : Relation.ReflTransGen Q.Adjacent (Sum.inr ()) c) :
    Sum.elim (fun k : {k // k ≠ i ∧ k ≠ j} => Relation.ReflTransGen P.Adjacent i k.1 ∨
      Relation.ReflTransGen P.Adjacent j k.1) (fun _ => True) c := by
  induction hc with
  | refl => trivial
  | tail _ hst ih =>
    obtain ⟨m, rfl, rfl⟩ := (hQ _ _).1 hst
    rcases hpm : T.partner m with ⟨k' | u', x'⟩
    swap
    · trivial
    simp only [Sum.elim_inl]
    have hm2 := T.origin_partner m
    rw [hpm] at hm2
    rcases hm : T.origin m with s | c <;> rw [hm] at hm2 <;> simp [origin] at hm2
    have hsgood : Relation.ReflTransGen P.Adjacent i s.1 ∨
        Relation.ReflTransGen P.Adjacent j s.1 := by
      obtain ⟨k | u, mx⟩ := m
      · obtain rfl := Sum.inl.inj hm
        exact ih
      · rcases hx : tubeParts (P.sides i) (P.sides j) mx with (q | q) | (q | q) <;>
          simp [origin, hx] at hm
        · subst hm
          exact Or.inl .refl
        · subst hm
          exact Or.inr .refl
    have hadj : P.Adjacent s.1 k'.1 := ⟨s, rfl, (congrArg Sigma.fst hm2).symm⟩
    exact hsgood.imp (·.tail hadj) (·.tail hadj)

/-- The Euler number with the tube is two less. -/
private theorem eulerNumber_eq [Fintype ι] [DecidableEq ι]
    {Q : PolygonPresentation V (TubePolygon i j)} (hQs : Q.sides = tubeSides P i j)
    (hQv : Q.vertexSet = range (fun m : Σ c, Fin (tubeSides P i j c) =>
      T.map m.1 (rim (tubeSides P i j m.1) (m.2 + (0 : ℝ))))) :
    Q.eulerNumber = P.eulerNumber - 2 := by
  have hvert : Subtype.val '' Q.vertexSet = Subtype.val '' P.vertexSet :=
    hQv ▸ T.image_corners
  have hcard : Q.vertexSet.ncard = P.vertexSet.ncard := by
    rw [← ncard_image_of_injective _ Subtype.val_injective, hvert,
      ncard_image_of_injective _ Subtype.val_injective]
  have hsum : ∀ h : ι → ℕ, (∑ k : {k // k ≠ i ∧ k ≠ j}, h k.1) + h i + h j = ∑ k, h k :=
    fun h => by
    rw [← Finset.sum_subtype (Finset.univ \ {i, j}) (by simp) h, add_assoc,
      ← Finset.sum_pair T.ne]
    exact Finset.sum_sdiff (Finset.subset_univ _)
  have hsides : ∑ c, tubeSides P i j c = (∑ k, P.sides k) + 2 := by
    rw [Fintype.sum_sum_type, ← hsum P.sides]
    simp [tubeSides]
    ring
  have hk : Fintype.card (TubePolygon i j) + 1 = Fintype.card ι := by
    have := hsum fun _ => 1
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at this
    rw [Fintype.card_sum, Fintype.card_unit]
    omega
  simp only [PolygonPresentation.eulerNumber, hQs, hcard, hsides]
  push_cast
  omega

end TubeCut

/-- **Two polygons replaced by a tube.** -/
theorem exists_presentation_tube [T2Space X] [Fintype ι] (P : PolygonPresentation U ι) {i j : ι}
    (hij : i ≠ j) {F : ℂ → X} (hF : ContinuousOn F tubeStrip) {v w : ℝ → ℝ}
    (hv : ContinuousOn v (Icc 0 1)) (hv0 : v 0 = 0) (hv1 : v 1 = 1)
    (hvm : StrictMonoOn v (Icc 0 1)) (hw : ContinuousOn w (Icc 0 1)) (hw0 : w 0 = 0)
    (hw1 : w 1 = 1) (hwm : StrictMonoOn w (Icc 0 1)) {li : Fin (P.sides i)}
    {lj : Fin (P.sides j)} {ei ej : Bool}
    (hbot : ∀ t ∈ Icc (0 : ℝ) 1, F ⟨v t, 0⟩ =
      P.map i (rim (P.sides i) ((li : ℕ) + P.sides i * turnParam ei t)))
    (htop : ∀ t ∈ Icc (0 : ℝ) 1, F ⟨w t, 3⟩ =
      P.map j (rim (P.sides j) ((lj : ℕ) + P.sides j * turnParam ej t)))
    (hseam : ∀ u ∈ Icc (0 : ℝ) 3, F ⟨1, u⟩ = F ⟨0, u⟩)
    (hmid : ∀ z ∈ tubeStrip, z.im ∈ Ioo (0 : ℝ) 3 →
      (∀ z' ∈ tubeStrip, F z' = F z → z'.im = z.im ∧
        (z'.re = z.re ∨ ((z.re = 0 ∨ z.re = 1) ∧ (z'.re = 0 ∨ z'.re = 1)))) ∧
      ∀ k, k ≠ i → k ≠ j → ∀ x ∈ closedBall (0 : ℂ) 1, (P.map k x : X) ≠ F z)
    (hV : V = (⋃ (k) (_ : k ≠ i ∧ k ≠ j), (fun x => (P.map k x : X)) '' closedBall 0 1) ∪
      F '' tubeStrip) :
    ∃ (κ : Type) (_ : Fintype κ) (Q : PolygonPresentation V κ),
      Q.eulerNumber = P.eulerNumber - 2 ∧ (Q.IsConnected →
        ∀ k, Relation.ReflTransGen P.Adjacent i k ∨ Relation.ReflTransGen P.Adjacent j k) := by
  classical
  obtain ⟨f, g, hf, hfm, hgm, hgf, hfg, hfr, hft⟩ :=
    exists_stripPolygon (Fin.pos li).ne' (Fin.pos lj).ne' hv hv0 hv1 hvm hw hw0 hw1 hwm
  let T : TubeCut P i j V := ⟨F, f, g, v, w, li, lj, ei, ej, hij, hv, hv0, hv1, hw, hw0, hw1,
    hbot, htop, hseam, hmid, hV, hfm, hgf, hfr, hft⟩
  obtain ⟨Q, hQs, hQv, hQa, -⟩ := exists_presentation_of_arcs (X := V) (tubeSides P i j)
    (fun c => by
      rcases c with k | u
      · exact P.two_le k.1
      · simp only [tubeSides, Sum.elim_inr]
        omega)
    T.map (fun c => by
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : ContinuousOn (T.raw c) (closedBall 0 1) := by
        rcases c with k | u
        · exact continuous_subtype_val.comp_continuousOn (P.continuousOn k.1)
        · exact hF.comp hf hfm
      refine ((continuousOn_iff_continuous_domRestrict.1 hc).subtype_mk
        fun z => T.raw_mem c z.2).congr fun z => ?_
      exact Subtype.ext (T.coe_map c z.2).symm)
    (fun y => by
      rcases (Set.ext_iff.1 hV _).1 y.2 with hy | ⟨p, hp, e⟩
      · obtain ⟨k, hk, z, hz, e⟩ := mem_iUnion₂.1 hy
        exact ⟨Sum.inl ⟨k, hk⟩, z, hz, Subtype.ext ((T.coe_map _ hz).trans e)⟩
      · refine ⟨Sum.inr (), g p, hgm hp, Subtype.ext ?_⟩
        rw [T.coe_map _ (hgm hp)]
        simp only [TubeCut.raw, Sum.elim_inr, T, hfg p hp, e])
    (fun c z hz c' z' hz' e => by
      have e' := congrArg Subtype.val e
      rw [T.coe_map c (ball_subset_closedBall hz), T.coe_map c' hz'] at e'
      exact T.interior_inj c hz c' hz' e')
    T.partner
    (fun m => T.origin_bijective.1 (by
      rw [T.origin_partner, T.origin_partner]
      rcases T.origin m with s | c <;> simp [P.partner_partner]))
    (fun m h => by
      have e := T.origin_partner m
      rw [h] at e
      rcases hm : T.origin m with s | c <;> simp [hm] at e
      exact P.partner_ne s e.symm)
    (fun m t ht => by
      obtain ⟨u, hu, e⟩ := T.exists_pt_partner m ht
      exact ⟨u, hu, Subtype.ext (by
        rw [T.coe_map _ (rim_mem_closedBall _ _), T.coe_map _ (rim_mem_closedBall _ _)]
        exact e)⟩)
    (fun m t ht c z hz e => T.side_inj m ht c hz (by
      have := congrArg Subtype.val e
      rwa [T.coe_map _ hz, T.coe_map _ (rim_mem_closedBall _ _)] at this))
  refine ⟨_, inferInstance, Q, T.eulerNumber_eq hQs hQv, fun hconn k => ?_⟩
  by_cases hki : k = i
  · exact Or.inl (hki ▸ .refl)
  by_cases hkj : k = j
  · exact Or.inr (hkj ▸ .refl)
  exact T.joined_of_reflTransGen hQa (c := Sum.inl ⟨k, hki, hkj⟩) (hconn.2 _ _)

end NormalSurfaces
