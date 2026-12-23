import Canon.Lemmas.Links3.Proofs.Tangle.PlanarCode
import Canon.Lemmas.Links3.Proofs.Tangle.SlabToBox
import Canon.Lemmas.Tangle.Raw.Presents
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeReidemeister

/-!
# Codes of plane diagrams of tangles

`Canon.VirtualTangleDiagram.IsProjectionOf` says that a code is read off the generic projection of a
tangle in the slab, and `TangleB.PD.Presents` that an oriented code is read off that of a tangle in
a box. A tangle in the slab becomes one in a box (`Published3.Links.Slab.toBox`), and a code with
its end points numbered round the strip becomes an official code with an orientation.

## Main results

* `Published3.Links.Slab.orientation`: the orientation of the official code.
* `Published3.Links.Slab.isProjectionOf_iff_presents`: the two notions agree.
-/

noncomputable section

open Set

namespace Published3.Links.Slab

open PlanarCode

variable {n m : ℕ} {R : ℝ}

/-- The orientation of the official code that the directions of an oriented code give. -/
def orientation (D : Canon.VirtualTangleDiagram (n + m)) :
    (rawCode D.toUnorientedVirtualTangleDiagram).Orientation where
  out d := D.isOutgoing ((place D.toUnorientedVirtualTangleDiagram).symm d)
  out_edge d := by
    have h := D.edge_outgoing ((place D.toUnorientedVirtualTangleDiagram).symm d)
    change D.isOutgoing ((place D.toUnorientedVirtualTangleDiagram).symm
      (place D.toUnorientedVirtualTangleDiagram _)) = _
    rw [Equiv.symm_apply_apply]
    exact h
  out_opp x := by
    have key : ∀ (b : Bool) (s : ZMod 4), (![false, b, true, !b] : Fin 4 → Bool) (s + 2 : ZMod 4) =
        !(![false, b, true, !b] : Fin 4 → Bool) s := by decide
    exact key _ x.2
  loopDir _ := true

variable {T : Canon.Tangle n m}

/-- The end of an arc at a standard end point: `true` stands for the final end. -/
def arcEnd (T : Canon.Tangle n m) (e : Fin n ⊕ Fin m) : Fin T.numArcs × Bool :=
  ((T.endpoint.symm e).1, decide ((T.endpoint.symm e).2 = 1))

/-- Every end of an arc lies at a standard end point. -/
theorem arcEnd_surjective : Function.Surjective (arcEnd T) := by
  rintro ⟨i, b⟩
  refine ⟨T.endpoint (i, if b then 1 else 0), ?_⟩
  cases b <;> simp [arcEnd]

/-- The component and the parameter of an end point. -/
theorem boundaryParam_eq (e : Fin n ⊕ Fin m) :
    T.boundaryParam (Canon.stripBoundaryEquiv n m e) =
      (Sum.inl (arcEnd T e).1, if (arcEnd T e).2 then 1 else 0) := by
  rw [Canon.Tangle.boundaryParam, Equiv.symm_apply_apply, arcEnd]
  generalize T.endpoint.symm e = x
  obtain ⟨i, b⟩ := x
  fin_cases b <;> simp

/-- The end points of the tangle in the box. -/
theorem toBox_endPoint (h : IsBound T R) (e : Fin n ⊕ Fin m) :
    (toBox h).endPoint (arcEnd T e) = boxMap R (Canon.tangleBoundaryPoint e) := by
  have := T.arc_endpoint (T.endpoint.symm e).1 (T.endpoint.symm e).2
  rw [Prod.mk.eta, Equiv.apply_symm_apply] at this
  rw [← this, arcEnd]
  generalize T.endpoint.symm e = x
  obtain ⟨i, b⟩ := x
  fin_cases b <;> simp [TangleB.endPoint, toBox]

/-- The two determinants of plane vectors differ by a sign, since one takes the second vector
first. -/
theorem det2_eq (u v : ℝ × ℝ) : TangleB.det2 u v = -Canon.Link.planeCross v u := by
  simp only [TangleB.det2, Canon.Link.planeCross]
  ring

/-- A crossing lies under a point of the tangle. -/
theorem exists_of_mem_crossings (h : IsBound T R) {x : ℝ × ℝ} (hx : x ∈ (toBox h).crossings) :
    ∃ p : T.Component × ℝ, p.2 ∈ T.domain p.1 ∧
      TangleB.proj ((toBox h).curve p.1 p.2) = x := by
  obtain ⟨a, ha, -, -, -, rfl, -⟩ := hx
  rw [toBox_carrier] at ha
  obtain ⟨y, hy, rfl⟩ := ha
  obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.1 hy
  exact ⟨(c, t), ht, by rw [toBox_curve]⟩

/-- The circles through no double point are those that meet no crossing. -/
theorem card_free_eq (h : IsBound T R) {ι : Type*} {strand : ι → T.Component × ℝ}
    (hrange : ∀ p, p ∈ Set.range strand ↔ p.2 ∈ T.domain p.1 ∧ T.IsDoublePoint p) :
    Nat.card {i : Fin T.numCircles // ∀ x, (strand x).1 ≠ Sum.inr i} =
      Nat.card {j : Fin T.numCircles //
        ∀ t, TangleB.proj ((toBox h).circle j t) ∉ (toBox h).crossings} := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun j => ⟨fun hj t ht => ?_, fun hj x hx => ?_⟩)
  · have hm := reduce_mem_domain (T := T) (p := (Sum.inr j, t)) (by simp [IsParam])
    have hf : TangleB.proj ((toBox h).curve (Sum.inr j) (reduce (Sum.inr j) t)) ∈
        (toBox h).crossings := by
      rw [toBox_curve, curve_reduce]
      exact ht
    obtain ⟨x, hx⟩ := (hrange (Sum.inr j, _)).2 ⟨hm,
      (isDoublePoint_iff h (isParam_of_mem_domain hm)).2 hf⟩
    exact hj x (congrArg Prod.fst hx)
  · obtain ⟨hd, hd'⟩ := (hrange _).1 ⟨x, rfl⟩
    have := (isDoublePoint_iff h (isParam_of_mem_domain hd)).1 hd'
    rw [hx] at this
    exact hj _ this

/-- The code of the projection of a tangle in the slab presents the tangle in the box. -/
theorem presents_of_isProjectionOf {D : Canon.VirtualTangleDiagram (n + m)} (h : IsBound T R)
    (hD : D.IsProjectionOf T) :
    (rawCode D.toUnorientedVirtualTangleDiagram).Presents (orientation D) (toBox h) := by
  obtain ⟨hg, strand, hinj, hrange, hcross, hin, hedge, hfree⟩ := hD
  refine ⟨(isGeneric_iff h).1 hg, ?_⟩
  set pos : (Fin D.numCrossings × Fin 4) ⊕ Fin (n + m) → T.Component × ℝ :=
    Sum.elim (fun y => strand (y.1, decide ((y.2 : ℕ) % 2 = 1))) T.boundaryParam with hpos
  have hdom : ∀ x, (strand x).2 ∈ T.domain (strand x).1 := fun x => ((hrange _).1 ⟨x, rfl⟩).1
  have hdouble : ∀ x, T.IsDoublePoint (strand x) := fun x => ((hrange _).1 ⟨x, rfl⟩).2
  have hIcc : ∀ x, (strand x).2 ∈ Icc (0 : ℝ) 1 := fun x => by
    have := hdom x
    rcases hx : (strand x).1 with i | j <;> rw [hx] at this
    exacts [this, Ico_subset_Icc_self this]
  have hposIcc : ∀ x, (pos x).2 ∈ Icc (0 : ℝ) 1 := by
    rintro (⟨c, s⟩ | e)
    · exact hIcc _
    · obtain ⟨e, rfl⟩ := (Canon.stripBoundaryEquiv n m).surjective e
      show (T.boundaryParam (Canon.stripBoundaryEquiv n m e)).2 ∈ _
      rw [boundaryParam_eq]
      cases (arcEnd T e).2 <;> simp
  have hft : ∀ c c' : Fin D.numCrossings, strand (c, false) ≠ strand (c', true) :=
    fun c c' e => by simpa using hinj e
  have hne : ∀ c, (toBox h).curve (strand (c, false)).1 (strand (c, false)).2 ≠
      (toBox h).curve (strand (c, true)).1 (strand (c, true)).2 := fun c e => by
    rw [toBox_curve, toBox_curve] at e
    exact hft c c (T.injOn (hdom _) (hdom _) (boxMap_injective h.1 e))
  have hproj : ∀ c, TangleB.proj ((toBox h).curve (strand (c, false)).1 (strand (c, false)).2) =
      TangleB.proj ((toBox h).curve (strand (c, true)).1 (strand (c, true)).2) := fun c => by
    rw [toBox_curve, toBox_curve]
    exact (meets_iff.1 (hcross c).1).symm
  have hparam : ∀ x, IsParam (T := T) (strand x) := fun x => isParam_of_mem_domain (hdom x)
  have hend : ∀ e, (toBox h).curve (T.boundaryParam (Canon.stripBoundaryEquiv n m e)).1
      (T.boundaryParam (Canon.stripBoundaryEquiv n m e)).2 =
        boxMap R (Canon.tangleBoundaryPoint e) := fun e => by
    rw [boundaryParam_eq, ← toBox_endPoint h e]
    rfl
  have hout : ∀ e, D.isInward (Canon.stripBoundaryEquiv n m e) = !(arcEnd T e).2 := fun e => by
    have := hin (Canon.stripBoundaryEquiv n m e)
    rw [boundaryParam_eq] at this
    cases hb : (arcEnd T e).2 <;> simpa [hb] using this
  refine ⟨fun d => (pos ((place D.toUnorientedVirtualTangleDiagram).symm d)).1,
    fun d => (pos ((place D.toUnorientedVirtualTangleDiagram).symm d)).2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨c, s⟩
    have hs : ∀ s : ZMod 4, (fun s : Fin 4 => decide ((s : ℕ) % 2 = 1)) (s + 2 : ZMod 4) =
        (fun s : Fin 4 => decide ((s : ℕ) % 2 = 1)) s := by decide
    have e := congrArg (fun b => strand (c, b)) (hs s)
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  · exact fun d => hposIcc _
  · exact fun c => ⟨hne c, hproj c⟩
  · intro c
    refine iff_of_true rfl ⟨(hproj c).symm, ?_⟩
    show ((toBox h).curve (strand (c, true)).1 (strand (c, true)).2).2.1 <
      ((toBox h).curve (strand (c, false)).1 (strand (c, false)).2).2.1
    rw [toBox_curve, toBox_curve]
    exact div_lt_div_of_pos_right (hcross c).2.1 h.1
  · intro c
    show false = D.isPositive c ↔ 0 < TangleB.det2
      (TangleB.proj (deriv ((toBox h).curve (strand (c, false)).1) (strand (c, false)).2))
      (TangleB.proj (deriv ((toBox h).curve (strand (c, true)).1) (strand (c, true)).2))
    rw [proj_toBox_deriv, proj_toBox_deriv, det2_eq, neg_pos]
    have ht := hg.transverse _ _ (hdom (c, true)) (hdom (c, false)) (hft c c).symm (hcross c).1
    have hp := (hcross c).2.2
    change Canon.Link.planeCross _ _ ≠ 0 at ht
    cases hb : D.isPositive c
    · simp only [hb, Bool.false_eq_true, false_iff, not_lt] at hp
      exact iff_of_true rfl (lt_of_le_of_ne hp ht)
    · exact iff_of_false (by simp) (not_lt.2 (hp.1 hb).le)
  · refine ⟨fun c _ => (isDoublePoint_iff h (hparam (c, false))).1 (hdouble _), ?_, ?_⟩
    · intro c _ c' _ hcc
      have hm : T.Meets (strand (c, false)) (strand (c', false)) :=
        (meets_iff (R := R)).2 (by rw [← toBox_curve h, ← toBox_curve h]; exact hcc)
      rcases hg.double _ _ _ (hdom (c, false)) (hdom (c', false)) (hdom (c, true)) hm
        (hcross c).1.symm with e | e | e
      · exact congrArg Prod.fst (hinj e)
      · exact absurd e (hft c c)
      · exact absurd e (hft c' c)
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := exists_of_mem_crossings h hx
      obtain ⟨⟨c, b⟩, rfl⟩ :=
        (hrange p).2 ⟨hp, (isDoublePoint_iff h (isParam_of_mem_domain hp)).2 hx⟩
      refine ⟨c, mem_univ _, ?_⟩
      cases b
      exacts [rfl, hproj c]
  · intro i
    refine ⟨arcEnd T (Sum.inl i), ?_, ?_, hout _, ?_⟩
    · exact congrArg Prod.fst (boundaryParam_eq (T := T) (Sum.inl i))
    · exact congrArg Prod.snd (boundaryParam_eq (T := T) (Sum.inl i))
    · rw [toBox_endPoint]
      simp [boxMap, Canon.tangleBoundaryPoint]
  · intro i j hij
    show ((toBox h).curve (T.boundaryParam (Canon.stripBoundaryEquiv n m (Sum.inl i))).1
      (T.boundaryParam (Canon.stripBoundaryEquiv n m (Sum.inl i))).2).1 <
      ((toBox h).curve (T.boundaryParam (Canon.stripBoundaryEquiv n m (Sum.inl j))).1
      (T.boundaryParam (Canon.stripBoundaryEquiv n m (Sum.inl j))).2).1
    rw [hend, hend]
    simpa [boxMap, Canon.tangleBoundaryPoint] using hij
  · intro x hx
    obtain ⟨i | j, rfl⟩ := arcEnd_surjective (T := T) x
    · exact ⟨i, (hend (Sum.inl i)).trans (toBox_endPoint h _).symm⟩
    · rw [toBox_endPoint] at hx
      simp [boxMap, Canon.tangleBoundaryPoint] at hx
  · intro i
    refine ⟨arcEnd T (Sum.inr i), ?_, ?_, hout _, ?_⟩
    · exact congrArg Prod.fst (boundaryParam_eq (T := T) (Sum.inr i))
    · exact congrArg Prod.snd (boundaryParam_eq (T := T) (Sum.inr i))
    · rw [toBox_endPoint]
      simp [boxMap, Canon.tangleBoundaryPoint, toBox]
  · intro i j hij
    show ((toBox h).curve (T.boundaryParam (Canon.stripBoundaryEquiv n m (Sum.inr i))).1
      (T.boundaryParam (Canon.stripBoundaryEquiv n m (Sum.inr i))).2).1 <
      ((toBox h).curve (T.boundaryParam (Canon.stripBoundaryEquiv n m (Sum.inr j))).1
      (T.boundaryParam (Canon.stripBoundaryEquiv n m (Sum.inr j))).2).1
    rw [hend, hend]
    simpa [boxMap, Canon.tangleBoundaryPoint] using hij
  · intro x hx
    obtain ⟨i | j, rfl⟩ := arcEnd_surjective (T := T) x
    · rw [toBox_endPoint] at hx
      simp [boxMap, Canon.tangleBoundaryPoint, toBox] at hx
    · exact ⟨j, (hend (Sum.inr j)).trans (toBox_endPoint h _).symm⟩
  · intro d hd
    have he : (place D.toUnorientedVirtualTangleDiagram).symm
        ((rawCode D.toUnorientedVirtualTangleDiagram).edge d) =
          D.edge ((place D.toUnorientedVirtualTangleDiagram).symm d) :=
      (place D.toUnorientedVirtualTangleDiagram).symm_apply_apply _
    obtain ⟨hc, δ, k, hδ, -, hk, hk0, hno⟩ := hedge _ hd
    simp only [he]
    generalize (place D.toUnorientedVirtualTangleDiagram).symm d = x at hc hk hk0 hno
    refine ⟨δ, hδ, hc, ?_, fun θ hθ hmem => ?_⟩
    · rcases hx : (pos x).1 with i | j
      · show (pos (D.edge x)).2 = (pos x).2 + δ
        rw [hk, hk0 i hx, Int.cast_zero, add_zero]
      · exact ⟨-k, by rw [hk]; push_cast; ring⟩
    · refine hno _ ⟨lt_add_of_pos_right _ hθ.1, add_lt_add_right hθ.2 _⟩
        ((isDoublePoint_iff h fun i hi => ?_).2 hmem)
      have h0 := hposIcc x
      have h1 := hposIcc (D.edge x)
      have h2 := hk0 i hi
      rw [h2, Int.cast_zero, add_zero] at hk
      exact ⟨by linarith [h0.1, hθ.1], by linarith [h1.2, hθ.2]⟩
  · exact hfree.trans (card_free_eq h hrange)

/-- Ends of arcs that are, from left to right, all those on one face of the slab are the ends at the
standard end points in their order. -/
theorem eq_arcEnd {N : ℕ} (h : IsBound T R) (ι : Fin N → Fin n ⊕ Fin m)
    (hι : ∀ i, Canon.tangleBoundaryPoint (ι i) 0 = i + 1) (f : Fin N → Fin T.numArcs × Bool)
    (hf : ∀ i, ∃ i', f i = arcEnd T (ι i'))
    (hmono : StrictMono fun i => ((toBox h).endPoint (f i)).1)
    (hsurj : ∀ i', ∃ i, (toBox h).endPoint (f i) = (toBox h).endPoint (arcEnd T (ι i')))
    (i : Fin N) : f i = arcEnd T (ι i) := by
  have hx : ∀ i', ((toBox h).endPoint (arcEnd T (ι i'))).1 = i' + 1 + R := fun i' => by
    rw [toBox_endPoint]
    simp [boxMap, hι]
  have hg : StrictMono fun i : Fin N => (i : ℝ) + 1 + R := fun i j hij => by simpa using hij
  have e := (hmono.range_inj hg).1 <| by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨i', hi'⟩ := hf i
      exact ⟨i', by simp only [hi', hx]⟩
    · rintro ⟨i', rfl⟩
      obtain ⟨i, hi⟩ := hsurj i'
      exact ⟨i, by simp only [hi, hx]⟩
  obtain ⟨i', hi'⟩ := hf i
  have ei := congrFun e i
  simp only [hi', hx, add_left_inj, Nat.cast_inj, Fin.val_inj] at ei
  rw [hi', ei]

/-- A code that presents the tangle in the box is the code of the projection of the tangle in the
slab. -/
theorem isProjectionOf_of_presents {D : Canon.VirtualTangleDiagram (n + m)} (h : IsBound T R)
    (hP : (rawCode D.toUnorientedVirtualTangleDiagram).Presents (orientation D) (toBox h)) :
    D.IsProjectionOf T := by
  obtain ⟨hg', comp, par, hopp, hIcc, hcross, hover, hdet, hbij, hbot, hbotm, hbots, htop, htopm,
    htops, hedge, hloops⟩ := hP
  have hg := (isGeneric_iff h).2 hg'
  have hparam : ∀ d, IsParam (T := T) (comp d, par d) := fun d _ _ => hIcc d
  let dart : Fin D.numCrossings × Bool →
      (rawCode D.toUnorientedVirtualTangleDiagram).Dart :=
    fun x => Sum.inl (x.1, if x.2 then 1 else 0)
  let strand : Fin D.numCrossings × Bool → T.Component × ℝ :=
    fun x => (comp (dart x), reduce (comp (dart x)) (par (dart x)))
  have hdom : ∀ x, (strand x).2 ∈ T.domain (strand x).1 := fun x =>
    reduce_mem_domain (hparam (dart x))
  have hcurve : ∀ x, (toBox h).curve (strand x).1 (strand x).2 =
      (toBox h).curve (comp (dart x)) (par (dart x)) := fun x => by
    rw [toBox_curve, toBox_curve]
    exact congrArg _ (curve_reduce _ _)
  have hderiv : ∀ x, deriv (T.shadow (strand x).1) (strand x).2 =
      TangleB.proj (deriv ((toBox h).curve (comp (dart x))) (par (dart x))) := fun x => by
    rw [proj_toBox_deriv, deriv_shadow, deriv_shadow]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v 0, v 2)) (deriv_reduce _ _)
  have hproj : ∀ c b, TangleB.proj ((toBox h).curve (strand (c, b)).1 (strand (c, b)).2) =
      TangleB.proj ((toBox h).curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0)))) := fun c b => by
    rw [hcurve]
    cases b
    exacts [rfl, (hcross c).2.symm]
  have hmeets : ∀ {p q : T.Component × ℝ}, T.Meets p q ↔
      TangleB.proj ((toBox h).curve p.1 p.2) = TangleB.proj ((toBox h).curve q.1 q.2) :=
    fun {p q} => by rw [toBox_curve, toBox_curve, meets_iff]
  have hdouble : ∀ x, T.IsDoublePoint (strand x) := fun x => by
    rw [isDoublePoint_iff h (isParam_of_mem_domain (hdom x)), hproj x.1 x.2]
    exact hbij.mapsTo (mem_univ x.1)
  have hft : ∀ c, strand (c, false) ≠ strand (c, true) := fun c e => by
    refine (hcross c).1 ?_
    have := hcurve (c, false)
    rw [e, hcurve] at this
    exact this.symm
  have hends : ∀ e : Fin n ⊕ Fin m, comp (Sum.inr e) = Sum.inl (arcEnd T e).1 ∧
      par (Sum.inr e) = (if (arcEnd T e).2 then 1 else 0) ∧
      D.isInward (Canon.stripBoundaryEquiv n m e) = !(arcEnd T e).2 := by
    choose eb hb₁ hb₂ hb₃ hb₄ using hbot
    choose et ht₁ ht₂ ht₃ ht₄ using htop
    have hb : ∀ i, eb i = arcEnd T (Sum.inl i) := by
      refine eq_arcEnd h Sum.inl (by simp [Canon.tangleBoundaryPoint]) eb (fun i => ?_) ?_
        fun i => ?_
      · obtain ⟨i' | j', he⟩ := arcEnd_surjective (T := T) (eb i)
        · exact ⟨i', he.symm⟩
        · have := hb₄ i
          rw [← he, toBox_endPoint] at this
          simp [boxMap, Canon.tangleBoundaryPoint] at this
      · simp only [hb₁, hb₂] at hbotm
        exact hbotm
      · obtain ⟨i', hi'⟩ := hbots (arcEnd T (Sum.inl i))
          (by rw [toBox_endPoint]; simp [boxMap, Canon.tangleBoundaryPoint])
        exact ⟨i', by rw [← hi', hb₁, hb₂]; rfl⟩
    have ht : ∀ i, et i = arcEnd T (Sum.inr i) := by
      refine eq_arcEnd h Sum.inr (by simp [Canon.tangleBoundaryPoint]) et (fun i => ?_) ?_
        fun i => ?_
      · obtain ⟨i' | j', he⟩ := arcEnd_surjective (T := T) (et i)
        · have := ht₄ i
          rw [← he, toBox_endPoint] at this
          simp [boxMap, Canon.tangleBoundaryPoint, toBox] at this
        · exact ⟨j', he.symm⟩
      · simp only [ht₁, ht₂] at htopm
        exact htopm
      · obtain ⟨i', hi'⟩ := htops (arcEnd T (Sum.inr i))
          (by rw [toBox_endPoint]; simp [boxMap, Canon.tangleBoundaryPoint, toBox])
        exact ⟨i', by rw [← hi', ht₁, ht₂]; rfl⟩
    rintro (i | j)
    · rw [← hb]
      exact ⟨hb₁ i, hb₂ i, hb₃ i⟩
    · rw [← ht]
      exact ⟨ht₁ j, ht₂ j, ht₃ j⟩
  have hrange : ∀ p, p ∈ Set.range strand ↔ p.2 ∈ T.domain p.1 ∧ T.IsDoublePoint p := by
    intro p
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨hdom x, hdouble x⟩
    · rintro ⟨hp, hd⟩
      obtain ⟨c, -, hc⟩ := hbij.surjOn ((isDoublePoint_iff h (isParam_of_mem_domain hp)).1 hd)
      have hm : ∀ b, T.Meets p (strand (c, b)) := fun b => hmeets.2 (hc.symm.trans (hproj c b).symm)
      rcases hg.double p _ _ hp (hdom (c, false)) (hdom (c, true)) (hm _) (hm _) with e | e | e
      exacts [⟨_, e.symm⟩, ⟨_, e.symm⟩, absurd e (hft c)]
  refine ⟨hg, strand, ?_, hrange, ?_, ?_, ?_, hloops.trans (card_free_eq h hrange).symm⟩
  · rintro ⟨c, b⟩ ⟨c', b'⟩ e
    obtain rfl : c = c' := hbij.injOn (mem_univ _) (mem_univ _) (by
      have e' := hproj c b
      rw [e, hproj] at e'
      exact e'.symm)
    cases b <;> cases b'
    exacts [rfl, absurd e (hft c), absurd e.symm (hft c), rfl]
  · intro c
    have hm : T.Meets (strand (c, true)) (strand (c, false)) :=
      hmeets.2 ((hproj c true).trans (hproj c false).symm)
    refine ⟨hm, ?_, ?_⟩
    · have ho : ((toBox h).curve (strand (c, true)).1 (strand (c, true)).2).2.1 <
          ((toBox h).curve (strand (c, false)).1 (strand (c, false)).2).2.1 := by
        rw [hcurve, hcurve]
        exact ((hover c).1 rfl).2
      rw [toBox_curve, toBox_curve] at ho
      exact (div_lt_div_iff_of_pos_right h.1).1 ho
    · have hd : false = D.isPositive c ↔
          0 < TangleB.det2 (deriv (T.shadow (strand (c, false)).1) (strand (c, false)).2)
            (deriv (T.shadow (strand (c, true)).1) (strand (c, true)).2) := by
        rw [hderiv, hderiv]
        exact hdet c
      have ht := hg.transverse _ _ (hdom (c, true)) (hdom (c, false)) (hft c).symm hm
      change Canon.Link.planeCross _ _ ≠ 0 at ht
      rw [det2_eq, neg_pos] at hd
      cases hb : D.isPositive c
      · exact iff_of_false (by simp) (not_lt.2 (hd.1 hb.symm).le)
      · rw [hb] at hd
        exact iff_of_true rfl (lt_of_le_of_ne (not_lt.1 fun h' => by simpa using hd.2 h') ht.symm)
  · intro i
    obtain ⟨e, rfl⟩ := (Canon.stripBoundaryEquiv n m).surjective i
    rw [(hends e).2.2, boundaryParam_eq]
    cases (arcEnd T e).2 <;> simp
  · intro pos x hx
    let pt : (rawCode D.toUnorientedVirtualTangleDiagram).Dart → T.Component × ℝ :=
      fun d => (comp d, reduce (comp d) (par d))
    have hpos : ∀ x, pos x = pt (place D.toUnorientedVirtualTangleDiagram x) := by
      rintro (⟨c, s⟩ | i)
      · have hs : ∀ s : ZMod 4, pt (Sum.inl (c, s + 2)) = pt (Sum.inl (c, s)) := fun s => by
          have ho := hopp (c, s)
          exact Prod.ext ho.1 (by
            show reduce (comp _) (par _) = reduce (comp _) (par _)
            rw [← ho.1, ← ho.2]
            rfl)
        fin_cases s
        · rfl
        · rfl
        · have hL : pos (Sum.inl (c, 2)) = pt (Sum.inl (c, 0)) :=
            congrArg (fun b => strand (c, b))
              (show decide (((2 : Fin 4) : ℕ) % 2 = 1) = false by decide)
          have hR : pt (place D.toUnorientedVirtualTangleDiagram (Sum.inl (c, 2))) =
            pt (Sum.inl (c, (0 + 2 : ZMod 4))) := rfl
          exact hL.trans ((hs 0).symm.trans hR.symm)
        · have hL : pos (Sum.inl (c, 3)) = pt (Sum.inl (c, 1)) :=
            congrArg (fun b => strand (c, b))
              (show decide (((3 : Fin 4) : ℕ) % 2 = 1) = true by decide)
          have hR : pt (place D.toUnorientedVirtualTangleDiagram (Sum.inl (c, 3))) =
            pt (Sum.inl (c, (1 + 2 : ZMod 4))) := rfl
          exact hL.trans ((hs 1).symm.trans hR.symm)
      · obtain ⟨e, rfl⟩ := (Canon.stripBoundaryEquiv n m).surjective i
        have he : place D.toUnorientedVirtualTangleDiagram
            (Sum.inr (Canon.stripBoundaryEquiv n m e)) = Sum.inr e :=
          congrArg Sum.inr ((Canon.stripBoundaryEquiv n m).symm_apply_apply e)
        refine Eq.trans ?_ (congrArg pt he.symm)
        show T.boundaryParam (Canon.stripBoundaryEquiv n m e) =
          (comp (Sum.inr e), reduce (comp (Sum.inr e)) (par (Sum.inr e)))
        rw [(hends e).1, (hends e).2.1]
        exact boundaryParam_eq e
    obtain ⟨δ, hδ, hc, hsp, hno⟩ := hedge (place D.toUnorientedVirtualTangleDiagram x) (by
      show D.isOutgoing ((place D.toUnorientedVirtualTangleDiagram).symm
        (place D.toUnorientedVirtualTangleDiagram x)) = true
      rw [Equiv.symm_apply_apply]
      exact hx)
    have he : (rawCode D.toUnorientedVirtualTangleDiagram).edge
        (place D.toUnorientedVirtualTangleDiagram x) =
          place D.toUnorientedVirtualTangleDiagram (D.edge x) := (place_edge _ x).symm
    have hdx : ∀ j, comp (place D.toUnorientedVirtualTangleDiagram x) = Sum.inr j →
        T.IsDoublePoint (pos x) := by
      rcases x with y | i
      · exact fun _ _ => hdouble _
      · intro j hj
        have e := congrArg Prod.fst (hpos (Sum.inr i))
        exact absurd (e.trans hj) (by simp [pos, Canon.Tangle.boundaryParam])
    rw [hpos] at hdx
    rw [hpos, hpos]
    generalize (place D.toUnorientedVirtualTangleDiagram (D.edge x) :
      (rawCode D.toUnorientedVirtualTangleDiagram).Dart) = d' at he ⊢
    generalize (place D.toUnorientedVirtualTangleDiagram x :
      (rawCode D.toUnorientedVirtualTangleDiagram).Dart) = d at hc hsp hno he hdx ⊢
    subst he
    set d' := (rawCode D.toUnorientedVirtualTangleDiagram).edge d
    obtain ⟨k₁, hk₁, hk₁'⟩ := exists_reduce_add (T := T) (comp d) (par d)
    obtain ⟨k₂, hk₂, hk₂'⟩ := exists_reduce_add (T := T) (comp d') (par d')
    obtain ⟨z, hz, hz'⟩ : ∃ z : ℤ, par d' = par d + δ + z ∧ ∀ i, comp d = Sum.inl i → z = 0 := by
      rcases hd : comp d with i | j <;> rw [hd] at hsp
      · exact ⟨0, by rw [Int.cast_zero, add_zero]; exact hsp, fun _ _ => rfl⟩
      · obtain ⟨z, hz⟩ := hsp
        exact ⟨z, by linarith, by simp⟩
    have hcr : ∀ t, TangleB.proj ((toBox h).curve (comp d) t) ∉ (toBox h).crossings →
        ∀ k : ℤ, (∀ i, comp d = Sum.inl i → k = 0) → ∀ u, t = u + k →
          TangleB.proj ((toBox h).curve (comp d) u) ∉ (toBox h).crossings := by
      rintro t ht k hk u rfl
      rwa [toBox_curve, curve_add_int _ _ hk, ← toBox_curve h] at ht
    refine ⟨hc, δ, k₂ - k₁ - z, hδ, not_lt.1 fun h1 => ?_, ?_, fun i hi => ?_, fun u hu hu' => ?_⟩
    · rcases hd : comp d with i | j
      · rw [hz' i hd, Int.cast_zero, add_zero] at hz
        linarith [(hIcc d').2, (hIcc d).1]
      · have hx' := (isDoublePoint_iff h (by simp [IsParam, pt, hd])).1 (hdx j hd)
        refine hcr _ (hno 1 ⟨one_pos, h1⟩) (k₁ + 1) (by simp [hd]) (reduce (comp d) (par d)) ?_ hx'
        push_cast
        linarith
    · show reduce (comp d) (par d) + δ = reduce (comp d') (par d') + _
      push_cast
      linarith
    · rw [hk₁' i hi, hz' i hi, hk₂' i (hc.trans hi)]
      rfl
    · change u ∈ Ioo (reduce (comp d) (par d)) (reduce (comp d) (par d) + δ) at hu
      refine hcr _ (hno (u - reduce (comp d) (par d)) ⟨by linarith [hu.1], by linarith [hu.2]⟩) k₁
        hk₁' u (by linarith) ((isDoublePoint_iff h fun i hi => ?_).1 hu')
      have h0 := hk₁' i hi
      have h2 := hz' i hi
      rw [h0, Int.cast_zero, add_zero] at hk₁
      rw [h2, Int.cast_zero, add_zero] at hz
      exact ⟨by linarith [hu.1, (hIcc d).1], by linarith [hu.2, (hIcc d').2]⟩

/-- **Codes of plane diagrams.** The oriented code `D` is the code of the projection of the tangle
`T` in the slab exactly when `D` is planar and, as an official code with an orientation, presents
the tangle `T` moved into a box. -/
theorem isProjectionOf_iff_presents (D : Canon.VirtualTangleDiagram (n + m)) (h : IsBound T R) :
    D.IsProjectionOf T ↔ ∃ hD : (rawCode D.toUnorientedVirtualTangleDiagram).IsPlanar,
      ((rawCode D.toUnorientedVirtualTangleDiagram).toPD hD).Presents
        (TangleB.PD.Orientation.ofRaw (orientation D)) (toBox h) := by
  constructor
  · intro hD
    have hp := (rawCode D.toUnorientedVirtualTangleDiagram).isPlanar_iff.2
      ((isPlanar_agreement _).1 hD.isPlanar)
    exact ⟨hp, (TangleB.PD.presents_toRaw _ _ _).1 (presents_of_isProjectionOf h hD)⟩
  · rintro ⟨hp, hD⟩
    exact isProjectionOf_of_presents h ((TangleB.PD.presents_toRaw _ _ _).2 hD)

end Published3.Links.Slab
