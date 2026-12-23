/-
Only one curve turns back on an edge when all turns belong to it and no two of them are adjacent.
-/
import Canon.Lemmas.NormalSurfaces.Pattern.OctagonSphere
import Canon.Lemmas.NormalSurfaces.Pattern.Gaps

/-!
# The curve of the turns

A turn is a pair of neighbouring switches of one edge on one curve.  A curve that meets an edge
at two places encloses a turn there.  Hence, when all turns lie on one curve and no two of them
share a switch, no curve meets an edge at three places and only that one meets an edge twice: two
octagons would be nested at both of their doubled edges, so the outer one would be nearer to both
ends of an edge that they cross once.

* `NormalSurfaces.rel_of_forall_between`: two octagons are not nested at both doubled edges.
* `NormalSurfaces.State.exists_isTurn_of_sameCurve`: a curve that comes back encloses a turn.
* `NormalSurfaces.State.hasNoTriple_of_isTurn`, `sameCurve_of_crossesTwice_of_isTurn`: the
  consequences, for `exists_octagonal_sphere_of_crossesTwice`.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface StateCircles

namespace NormalSurfaces

open CornerArc

/-- A kind with arcs at two corners of a face has none at the third, and turns to the other two
corners across the edge opposite to the second. -/
theorem arcNumber_doubled : ∀ (k : Fin 10) (a p q c : Fin 4), a ≠ p → a ≠ q → a ≠ c → p ≠ q →
    p ≠ c → q ≠ c → arcNumber k a p = 1 → arcNumber k a q = 1 →
      arcNumber k a c = 0 ∧ arcNumber k q c = 1 ∧ arcNumber k q a = 1 ∧ arcNumber k q p = 0 := by
  decide +kernel

/-- **Nested octagons**: when the ends of one class on an edge enclose ends of the class of `γ₀`
wherever two of them differ, and no class has more than two ends on an edge, a class with two
ends on an edge is that of `γ₀`. -/
theorem rel_of_forall_between {A : Fin 4 → Fin 4 → ℕ} (hA : IsArcBalanced A)
    {r : Setoid (CornerArc A)} (hr : JoinsEnds r) (hmin : ∀ s, JoinsEnds s → r ≤ s)
    (h2 : ∀ α, CrossesAtMostTwice r α) (γ₀ : CornerArc A)
    (hin : ∀ (α β : CornerArc A) (p q : Fin 4), r α β → α.EndsOn p q → β.EndsOn p q →
      α.indexFrom p q < β.indexFrom p q → ∃ γ δ, r γ₀ γ ∧ r γ δ ∧ γ.EndsOn p q ∧ δ.EndsOn p q ∧
        α.indexFrom p q ≤ γ.indexFrom p q ∧ γ.indexFrom p q < δ.indexFrom p q ∧
          δ.indexFrom p q ≤ β.indexFrom p q)
    {α β : CornerArc A} {p q : Fin 4} (hαβ : r α β) (hα : α.EndsOn p q) (hβ : β.EndsOn p q)
    (hne : α.indexFrom p q ≠ β.indexFrom p q) : r α γ₀ := by
  classical
  by_contra hno
  choose K hK using fun α => exists_kind_of_crossesAtMostTwice hA hr hmin (h2 α)
  have hone : ∀ {α β : CornerArc A}, r α β → arcNumber (K α) β.face β.corner = 1 := by
    intro α β h
    have := arcNumber_le_one (K α) β.face β.corner
    have h' := hK α β.face β.corner
    have : 0 < (classArcs r α β.face β.corner).ncard :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨β, h, rfl, rfl⟩
    omega
  have hex : ∀ {α : CornerArc A} {a b : Fin 4}, arcNumber (K α) a b = 1 →
      ∃ β, r α β ∧ β.face = a ∧ β.corner = b := fun {α a b} h =>
    Set.nonempty_of_ncard_ne_zero ((hK α a b).trans h ▸ one_ne_zero)
  have huniq : ∀ {α β : CornerArc A}, r α β → α.face = β.face → α.corner = β.corner → α = β :=
    fun {α β} h hf hc => (Set.ncard_le_one_iff (Set.toFinite _)).1
      ((hK α α.face α.corner).trans_le (arcNumber_le_one _ _ _)) ⟨Setoid.refl' r α, rfl, rfl⟩
      ⟨h, hf.symm, hc.symm⟩
  -- an end seen in another face at the edge
  have move : ∀ {α : CornerArc A} {a p q : Fin 4}, α.EndsOn p q → a ≠ p → a ≠ q →
      ∃ γ, r α γ ∧ γ.face = a ∧ γ.EndsOn p q ∧ γ.indexFrom p q = α.indexFrom p q := by
    intro α a p q h hp hq
    obtain ⟨γ, hf, he, hi⟩ := exists_indexFrom_eq A h.1 hp hq (i := α.indexFrom p q)
      ((hA.2 p q α.face a h.1 h.2.1 h.2.2.1 hp hq) ▸ indexFrom_lt h)
    exact ⟨γ, hr α γ p q h he hi.symm, hf, he, hi⟩
  -- two ends of a class in one face of an edge are its arcs at both corners
  have both : ∀ {γ δ : CornerArc A} {p q : Fin 4}, r γ δ → γ.face = δ.face → γ.EndsOn p q →
      δ.EndsOn p q → γ.indexFrom p q < δ.indexFrom p q → γ.corner = p ∧ δ.corner = q := by
    intro γ δ p q h hf hγ hδ hlt
    have hne : γ.corner ≠ δ.corner := fun e => lt_irrefl (γ.indexFrom p q)
      (by conv_rhs => rw [huniq h hf e]
          exact hlt)
    rcases hγ.2.2.2 with e | e <;> rcases hδ.2.2.2 with e' | e'
    · exact absurd (e.trans e'.symm) hne
    · exact ⟨e, e'⟩
    · have := (indexFrom_lt_iff hδ).2 e'
      exact absurd ((indexFrom_lt_iff hγ).1 (hf ▸ hlt.trans this)) (e ▸ hγ.1.symm)
    · exact absurd (e.trans e'.symm) hne
  -- inside a pair of the outer class lies one of the inner class
  have inner : ∀ {u v : CornerArc A} {p q : Fin 4}, r α u → r α v → u.face = v.face →
      u.corner = p → v.corner = q → p ≠ q → ∃ w z, r γ₀ w ∧ r γ₀ z ∧ w.face = u.face ∧
        z.face = u.face ∧ w.corner = p ∧ z.corner = q ∧ u.index < w.index := by
    intro u v p q hu hv hf huc hvc hpq
    have hue : u.face ≠ p ∧ u.face ≠ q :=
      ⟨huc ▸ u.face_ne_corner hA, hf ▸ hvc ▸ v.face_ne_corner hA⟩
    have hu' : u.EndsOn p q := ⟨hpq, hue.1, hue.2, .inl huc⟩
    have hv' : v.EndsOn p q := ⟨hpq, hf ▸ hue.1, hf ▸ hue.2, .inr hvc⟩
    have hlt : u.indexFrom p q < v.indexFrom p q :=
      ((indexFrom_lt_iff hu').2 huc).trans_le
        (hf ▸ not_lt.1 fun h => hpq (((indexFrom_lt_iff hv').1 h).symm.trans hvc))
    obtain ⟨γ, δ, hγ₀, hγδ, hγ, hδ, h₁, h₂, -⟩ :=
      hin u v p q (Setoid.trans' r (Setoid.symm' r hu) hv) hu' hv' hlt
    obtain ⟨w, hw, hwf, hwe, hwi⟩ := move hγ hue.1 hue.2
    obtain ⟨z, hz, hzf, hze, hzi⟩ := move hδ hue.1 hue.2
    have hw₀ := Setoid.trans' r hγ₀ hw
    have hz₀ := Setoid.trans' r (Setoid.trans' r hγ₀ hγδ) hz
    obtain ⟨hwc, hzc⟩ := both (Setoid.trans' r (Setoid.symm' r hw₀) hz₀) (hwf.trans hzf.symm)
      hwe hze (by omega)
    refine ⟨w, z, hw₀, hz₀, hwf, hzf, hwc, hzc, ?_⟩
    have hne : u.indexFrom p q ≠ w.indexFrom p q := fun e => hno (Setoid.trans' r hu
      (Setoid.trans' r (hr u w p q hu' hwe e) (Setoid.symm' r hw₀)))
    have e₁ : u.indexFrom p q = u.index := if_pos huc
    have e₂ : w.indexFrom p q = w.index := if_pos hwc
    omega
  -- an arc continues across an edge that its class crosses once
  have cont : ∀ {γ u v : CornerArc A} {p c : Fin 4}, r γ u → r γ v → u.corner = p →
      v.corner = c → v.face ≠ p → u.face ≠ c → p ≠ c → arcNumber (K γ) v.face p = 0 →
      u.index + v.index + 1 = A v.face p + A v.face c := by
    intro γ u v p c hu hv huc hvc hp hc hpc h0
    have hu' : u.EndsOn p c := ⟨hpc, huc ▸ u.face_ne_corner hA, hc, .inl huc⟩
    obtain ⟨w, hw, hwf, hwe, hwi⟩ := move hu' hp (hvc ▸ v.face_ne_corner hA)
    have hwc : w.corner = c := hwe.2.2.2.resolve_left fun e => by
      rw [← hwf, ← e, hone (Setoid.trans' r hu hw)] at h0
      exact one_ne_zero h0
    obtain rfl : w = v := huniq (Setoid.trans' r (Setoid.symm' r (Setoid.trans' r hu hw)) hv)
      hwf (hwc.trans hvc.symm)
    have := w.index_lt
    rw [hwc] at this
    simp only [indexFrom, if_pos huc, if_neg (hwc ▸ hpc.symm)] at hwi
    omega
  -- the pair in one face, the turned pair in another
  obtain ⟨α', hα', hfα, hα'e, hα'i⟩ := move hα hβ.2.1 hβ.2.2.1
  have hαβ' : r α' β := Setoid.trans' r (Setoid.symm' r hα') hαβ
  obtain ⟨u, v, hu, hv, huv, p, q, hpq, huc, hvc⟩ : ∃ u v, r α u ∧ r α v ∧ u.face = v.face ∧
      ∃ p q, p ≠ q ∧ u.corner = p ∧ v.corner = q := by
    rcases hne.lt_or_gt with h | h
    · obtain ⟨e, e'⟩ := both hαβ' hfα hα'e hβ (hα'i.symm ▸ h)
      exact ⟨α', β, hα', hαβ, hfα, p, q, hα.1, e, e'⟩
    · obtain ⟨e, e'⟩ := both (Setoid.symm' r hαβ') hfα.symm hβ hα'e (hα'i.symm ▸ h)
      exact ⟨β, α', hαβ, hα', hfα.symm, p, q, hα.1, e, e'⟩
  obtain ⟨a, ha⟩ : ∃ a, u.face = a := ⟨_, rfl⟩
  have hva : v.face = a := huv.symm.trans ha
  have hap : a ≠ p := ha ▸ huc ▸ u.face_ne_corner hA
  have haq : a ≠ q := hva ▸ hvc ▸ v.face_ne_corner hA
  obtain ⟨hca, hcp, hcq⟩ := fourthCorner_ne a p q hap haq hpq
  set c := fourthCorner a p q
  have ku : arcNumber (K α) a p = 1 := huc ▸ ha ▸ hone hu
  have kv : arcNumber (K α) a q = 1 := hvc ▸ hva ▸ hone hv
  obtain ⟨-, k₁, k₂, k₃⟩ := arcNumber_doubled _ a p q c hap haq hca.symm hpq hcp.symm hcq.symm ku kv
  obtain ⟨x, hx, hxf, hxc⟩ := hex k₁
  obtain ⟨y, hy, hyf, hyc⟩ := hex k₂
  obtain ⟨w, z, hw, hz, hwf, hzf, hwc, hzc, hlt⟩ := inner hu hv huv huc hvc hpq
  obtain ⟨x', y', hx', -, hx'f, -, hx'c, -, hlt'⟩ :=
    inner hx hy (hxf.trans hyf.symm) hxc hyc hca
  have l₁ : arcNumber (K γ₀) a p = 1 := hwc ▸ hwf.trans ha ▸ hone hw
  have l₂ : arcNumber (K γ₀) a q = 1 := hzc ▸ hzf.trans ha ▸ hone hz
  obtain ⟨-, -, -, l₃⟩ := arcNumber_doubled _ a p q c hap haq hca.symm hpq hcp.symm hcq.symm l₁ l₂
  have s₁ := cont hu hx huc hxc (hxf ▸ hpq.symm) (ha ▸ hca.symm) hcp.symm (hxf ▸ k₃)
  have s₂ := cont hw hx' hwc hx'c (hx'f ▸ hxf ▸ hpq.symm) (hwf.trans ha ▸ hca.symm) hcp.symm
    (hx'f ▸ hxf ▸ l₃)
  rw [hx'f] at s₂
  omega

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q : State g N}

/-- Two crossings of one curve at neighbouring switches of an edge. -/
def IsTurn (Q : State g N) (φ ψ : Q.Crossing) : Prop :=
  circleSetoid Q.endPerm Q.sidePerm φ ψ ∧ ∃ p q, φ.OnEdge p q ∧ ψ.OnEdge p q ∧
    ψ.switchIndex p q = φ.switchIndex p q + 1

/-- A turn crosses an edge twice. -/
theorem IsTurn.crossesTwice {φ ψ : Q.Crossing} (h : Q.IsTurn φ ψ) : Q.CrossesTwice φ ψ := by
  obtain ⟨hc, p, q, hφ, hψ, hi⟩ := h
  exact ⟨hc, p, q, hφ, hψ, by omega⟩

open Classical in
/-- Along a part of an edge without switches the component and the number stay. -/
theorem component_of_forall_not_isSwitch {t : τ} {p q : Fin 4} {x y : Point N}
    (hx : x.OnEdge p q) (hy : y.OnEdge p q) (hpq : p ≠ q) (hle : x.1 q ≤ y.1 q)
    (h : ∀ k, x.1 q ≤ k → k < y.1 q → ¬ Q.IsSwitch t p q k) :
    (Q.faceRegions t).component x y ∧
      Nat.count (Q.IsSwitch t p q) (y.1 q) = Nat.count (Q.IsSwitch t p q) (x.1 q) := by
  induction hd : y.1 q - x.1 q generalizing y with
  | zero =>
    rw [Point.eq_of_edge hpq hx hy (by omega)]
    exact ⟨Setoid.refl' _ y, rfl⟩
  | succ d ih =>
    have := y.le_succ q
    obtain ⟨z, hz, hzq⟩ := Point.exists_onEdge (N := N) hpq (j := x.1 q + d) (by omega)
    obtain ⟨hc, hn⟩ := ih hz (by omega) (fun k h₁ h₂ => h k h₁ (by omega)) (by omega)
    have hsw := h _ (Nat.le_add_right _ d) (by omega)
    have hsame : z ∈ Q.pts t ↔ y ∈ Q.pts t :=
      by_contra fun hne => hsw ⟨z, y, hz, hy, hzq, by omega, hne⟩
    have hadj : z.Adj y := by
      have := hz.add_eq hpq
      have := hy.add_eq hpq
      exact ⟨p, q, hpq, fun c h h' => ⟨hz c h h', hy c h h'⟩, by omega, by omega⟩
    refine ⟨Setoid.trans' _ hc (Q.component_iff.2 ?_), ?_⟩
    · by_cases hm : z ∈ Q.pts t
      · exact .inl (Q.conn_of_adj hadj hm (hsame.1 hm))
      · exact .inr (Q.dual.conn_of_adj hadj hm fun h' => hm (hsame.2 h'))
    · rw [show y.1 q = x.1 q + d + 1 by omega, Nat.count_succ, if_neg hsw, add_zero, ← hzq, hn]

open Classical in
/-- **The ends of a run make a turn**: two points of one component of an edge with only the other
colour between them. -/
theorem exists_isTurn_of_run {t : τ} {p q a : Fin 4} (hpq : p ≠ q) (hap : a ≠ p) (haq : a ≠ q)
    {u v : Point N} (hu : u.OnEdge p q) (hv : v.OnEdge p q) (huv : u.1 q + 1 < v.1 q)
    (hc : (Q.faceRegions t).component u v)
    (hin : ∀ x : Point N, x.OnEdge p q → u.1 q < x.1 q → x.1 q < v.1 q →
      ¬(x ∈ Q.pts t ↔ u ∈ Q.pts t)) :
    ∃ χ ω : Q.Crossing, Q.IsTurn χ ω ∧ χ.tetrahedron = t ∧ ω.tetrahedron = t ∧ χ.OnEdge p q ∧
      ω.OnEdge p q ∧ χ.switchIndex p q = Nat.count (Q.IsSwitch t p q) (u.1 q) ∧
      ω.switchIndex p q = χ.switchIndex p q + 1 ∧
      ω.switchIndex p q = Nat.count (Q.IsSwitch t p q) (v.1 q - 1) := by
  have hidx : ∀ {χ : Q.Crossing}, χ.tetrahedron = t → χ.switchIndex p q =
      Nat.count (Q.IsSwitch t p q) (χ.position q) := fun e => by
    rw [Crossing.switchIndex, e]
    rfl
  have := v.le_succ q
  obtain ⟨u', hu', hu'q⟩ := Point.exists_onEdge (N := N) hpq (j := u.1 q + 1) (by omega)
  obtain ⟨v', hv', hv'q⟩ := Point.exists_onEdge (N := N) hpq (j := v.1 q - 1) (by omega)
  have hcu := hin u' hu' (by omega) (by omega)
  have hcv := hin v' hv' (by omega) (by omega)
  have hcuv : u ∈ Q.pts t ↔ v ∈ Q.pts t := by
    rcases Q.component_iff.1 hc with h' | h'
    · exact iff_of_true h'.1 h'.2.1
    · exact iff_of_false h'.1 h'.2.1
  have hs₁ : Q.IsSwitch t p q (u.1 q) := ⟨u, u', hu, hu', rfl, hu'q, fun e => hcu e.symm⟩
  have hs₂ : Q.IsSwitch t p q (v.1 q - 1) :=
    ⟨v', v, hv', hv, hv'q, by omega, fun e => hcv (e.trans hcuv.symm)⟩
  obtain ⟨χ, hχt, hχf, hχ, hχi⟩ :=
    Q.exists_crossing t hpq hap haq hs₁.switchesBefore_lt
  obtain ⟨ω, hωt, hωf, hω, hωi⟩ :=
    Q.exists_crossing t hpq hap haq hs₂.switchesBefore_lt
  -- no switch inside the run
  have hrun : ∀ k, u'.1 q ≤ k → k < v'.1 q → ¬ Q.IsSwitch t p q k := by
    rintro k h₁ h₂ ⟨k₁, k₂, hk₁, hk₂, e₁, e₂, hne⟩
    have := hin k₁ hk₁ (by omega) (by omega)
    have := hin k₂ hk₂ (by omega) (by omega)
    exact hne (by tauto)
  obtain ⟨hmid, hmidcount⟩ := component_of_forall_not_isSwitch hu' hv' hpq (by omega) hrun
  rw [hu'q, hv'q, Nat.count_succ, if_pos hs₁] at hmidcount
  -- the two crossings lie between the same components
  have hpos₁ : χ.position q = u.1 q := (hχt ▸ hχ.isSwitch).eq_of_switchesBefore hs₁
    (by rw [← hχi, Crossing.switchIndex, hχt])
  have hpos₂ : ω.position q = v.1 q - 1 := (hωt ▸ hω.isSwitch).eq_of_switchesBefore hs₂
    (by rw [← hωi, Crossing.switchIndex, hωt])
  have same : circleSetoid Q.endPerm Q.sidePerm χ ω := by
    refine sameCurve_iff.2 ⟨hωt.trans hχt.symm, ?_⟩
    rw [hχt]
    have hs := hχ.step
    have hs' := hω.step
    unfold Crossing.position at hpos₁ hpos₂
    have hcv' : ¬(v' ∈ Q.pts t ↔ v ∈ Q.pts t) := fun e => hcv (e.trans hcuv.symm)
    by_cases hm : u ∈ Q.pts t
    · have hu'X : u' ∉ Q.pts t := fun e => hcu (iff_of_true e hm)
      have hv'X : v' ∉ Q.pts t := fun e => hcv (iff_of_true e hm)
      have e₁ : χ.near = u ∧ χ.far = u' := by
        rcases hs with e | e
        · exact absurd (Point.eq_of_edge hpq hχ.2.1 hu' (by omega) ▸ hχt ▸ χ.near_mem) hu'X
        · exact ⟨Point.eq_of_edge hpq hχ.2.1 hu (by omega),
            Point.eq_of_edge hpq hχ.2.2 hu' (by omega)⟩
      have e₂ : ω.near = v ∧ ω.far = v' := by
        rcases hs' with e | e
        · exact ⟨Point.eq_of_edge hpq hω.2.1 hv (by omega),
            Point.eq_of_edge hpq hω.2.2 hv' (by omega)⟩
        · exact absurd (Point.eq_of_edge hpq hω.2.1 hv' (by omega) ▸ hωt ▸ ω.near_mem) hv'X
      rw [e₁.1, e₁.2, e₂.1, e₂.2]
      exact ⟨(Q.component_iff.1 hc).resolve_right fun e => e.1 hm,
        (Q.component_iff.1 hmid).resolve_left fun e => hu'X e.1⟩
    · have hu'Y : u' ∈ Q.pts t := by_contra fun e => hcu (iff_of_false e hm)
      have hvX : v ∉ Q.pts t := fun e => hm (hcuv.2 e)
      have e₁ : χ.near = u' ∧ χ.far = u := by
        rcases hs with e | e
        · exact ⟨Point.eq_of_edge hpq hχ.2.1 hu' (by omega),
            Point.eq_of_edge hpq hχ.2.2 hu (by omega)⟩
        · exact absurd (Point.eq_of_edge hpq hχ.2.1 hu (by omega) ▸ hχt ▸ χ.near_mem) hm
      have e₂ : ω.near = v' ∧ ω.far = v := by
        rcases hs' with e | e
        · exact absurd (Point.eq_of_edge hpq hω.2.1 hv (by omega) ▸ hωt ▸ ω.near_mem) hvX
        · exact ⟨Point.eq_of_edge hpq hω.2.1 hv' (by omega),
            Point.eq_of_edge hpq hω.2.2 hv (by omega)⟩
      rw [e₁.1, e₁.2, e₂.1, e₂.2]
      exact ⟨(Q.component_iff.1 hmid).resolve_right fun e => e.1 hu'Y,
        (Q.component_iff.1 hc).resolve_left fun e => hm e.1⟩
  have hi : ω.switchIndex p q = χ.switchIndex p q + 1 := by
    rw [hidx hωt, hidx hχt, hpos₁, hpos₂, hmidcount]
  exact ⟨χ, ω, ⟨same, p, q, hχ, hω, hi⟩, hχt, hωt, hχ, hω, by rw [hidx hχt, hpos₁], hi,
    by rw [hidx hωt, hpos₂]⟩

/-- **A curve that comes back to an edge encloses a turn.** -/
theorem exists_isTurn_of_sameCurve {φ ψ : Q.Crossing} {p q : Fin 4}
    (h : circleSetoid Q.endPerm Q.sidePerm φ ψ) (hφ : φ.OnEdge p q) (hψ : ψ.OnEdge p q)
    (hlt : φ.switchIndex p q < ψ.switchIndex p q) :
    ∃ χ ω : Q.Crossing, Q.IsTurn χ ω ∧ χ.tetrahedron = φ.tetrahedron ∧
      ω.tetrahedron = φ.tetrahedron ∧ χ.OnEdge p q ∧ ω.OnEdge p q ∧
      φ.switchIndex p q ≤ χ.switchIndex p q ∧ ω.switchIndex p q = χ.switchIndex p q + 1 ∧
      ω.switchIndex p q ≤ ψ.switchIndex p q := by
  classical
  obtain ⟨ht, hn, hf⟩ := conn_of_sameCurve h
  set t := φ.tetrahedron
  set a := φ.position q with ha
  set b := ψ.position q with hb
  have hsa := hφ.isSwitch
  have hsb := ht ▸ hψ.isSwitch
  have hidx : ∀ {χ : Q.Crossing}, χ.tetrahedron = t → χ.switchIndex p q =
      Nat.count (Q.IsSwitch t p q) (χ.position q) := fun e => by
    rw [Crossing.switchIndex, e]
    rfl
  have hab : a < b := by
    by_contra e
    have := Nat.count_monotone (Q.IsSwitch t p q) (not_lt.1 e)
    rw [← hidx ht, ← hidx rfl] at this
    omega
  have hpq := hφ.1
  -- the lower point of the first, and the point of the second with its colour
  obtain ⟨x, y, z, hx, hy, hz, hxa, hya, hzb, hxy, hxz, hcomp⟩ :
      ∃ x y z : Point N, x.OnEdge p q ∧ y.OnEdge p q ∧ z.OnEdge p q ∧ x.1 q = a ∧ y.1 q = a + 1 ∧
        b ≤ z.1 q ∧ z.1 q ≤ b + 1 ∧ ¬(y ∈ Q.pts t ↔ x ∈ Q.pts t) ∧
          (Q.faceRegions t).component x z := by
    have hs := hφ.step
    have hs' := hψ.step
    have hnY := φ.near_mem
    have hfX := φ.far_notMem
    unfold Crossing.position at ha hb
    rcases hs with e | e
    · exact ⟨φ.far, φ.near, ψ.far, hφ.2.2, hφ.2.1, hψ.2.2, by omega, by omega, by omega,
        by omega, fun e' => hfX (e'.1 hnY), Q.component_iff.2 (.inr hf)⟩
    · exact ⟨φ.near, φ.far, ψ.near, hφ.2.1, hφ.2.2, hψ.2.1, by omega, by omega, by omega,
        by omega, fun e' => hfX (e'.2 hnY), Q.component_iff.2 (.inl hn)⟩
  have hlast : y.1 q < z.1 q := by
    refine lt_of_le_of_ne (by omega) fun e => hxz ?_
    have hyz : y = z := Point.eq_of_edge hpq hy hz e
    rcases Q.component_iff.1 hcomp with h' | h'
    · exact iff_of_true (hyz ▸ h'.2.1) h'.1
    · exact iff_of_false (hyz ▸ h'.2.1) h'.1
  obtain ⟨u, v, h0, hau, huv, hvz, hc, hin⟩ :=
    exists_short_gap hpq hx hy hz hcomp (by omega) hlast hxz
  obtain ⟨χ, ω, hturn, hχt, hωt, hχ, hω, hχi, hi, hωi⟩ := exists_isTurn_of_run hpq hφ.face_ne.1
    hφ.face_ne.2 (fun c h h' => (h0 c h h').1) (fun c h h' => (h0 c h h').2) huv hc hin
  refine ⟨χ, ω, hturn, hχt, hωt, hχ, hω, ?_, hi, ?_⟩
  · rw [hχi, hidx rfl]
    exact Nat.count_monotone _ (by omega)
  · rw [hωi, hidx ht]
    exact Nat.count_monotone _ (by omega)

variable (hone : ∀ φ ψ φ' ψ', Q.IsTurn φ ψ → Q.IsTurn φ' ψ' →
    circleSetoid Q.endPerm Q.sidePerm φ φ')
  (hadj : ∀ φ ψ χ, Q.IsTurn φ ψ → Q.IsTurn ψ χ → ∀ p q, φ.OnEdge p q → ψ.OnEdge p q →
    χ.OnEdge p q → ψ.switchIndex p q = φ.switchIndex p q + 1 →
      χ.switchIndex p q ≠ ψ.switchIndex p q + 1)

include hone hadj in
/-- **No curve meets an edge at three places**, when all turns lie on one curve and none are
adjacent. -/
theorem hasNoTriple_of_isTurn : Q.HasNoTriple := by
  -- on the curve of the turns every switch between two crossings
  have fill : ∀ (n : ℕ) (φ ψ χ ω : Q.Crossing) (p q : Fin 4), Q.IsTurn χ ω →
      circleSetoid Q.endPerm Q.sidePerm χ φ → circleSetoid Q.endPerm Q.sidePerm φ ψ →
      φ.OnEdge p q → ψ.OnEdge p q → ψ.switchIndex p q = φ.switchIndex p q + n →
      ∀ l, φ.switchIndex p q ≤ l → l ≤ ψ.switchIndex p q → ∃ θ : Q.Crossing,
        circleSetoid Q.endPerm Q.sidePerm φ θ ∧ θ.OnEdge p q ∧ θ.switchIndex p q = l := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro φ ψ χ ω p q hχω hχ hφψ hφ hψ hn l hl hl'
      by_cases e : l = φ.switchIndex p q
      · exact ⟨φ, Setoid.refl' _ φ, hφ, e.symm⟩
      by_cases e' : l = ψ.switchIndex p q
      · exact ⟨ψ, hφψ, hψ, e'.symm⟩
      obtain ⟨u, v, huv, -, -, hu, hv, h₁, h₂, h₃⟩ :=
        exists_isTurn_of_sameCurve hφψ hφ hψ (by omega)
      have hφu : circleSetoid Q.endPerm Q.sidePerm φ u :=
        Setoid.trans' _ (Setoid.symm' _ hχ) (hone _ _ _ _ hχω huv)
      have hφv := Setoid.trans' _ hφu huv.1
      rcases le_or_gt l (u.switchIndex p q) with hle | hgt
      · exact ih _ (by omega) φ u χ ω p q hχω hχ hφu hφ hu
          (Nat.add_sub_cancel' h₁).symm l hl hle
      · obtain ⟨θ, hθ, hθ'⟩ := ih _ (by omega) v ψ χ ω p q hχω (Setoid.trans' _ hχ hφv)
          (Setoid.trans' _ (Setoid.symm' _ hφv) hφψ) hv hψ (Nat.add_sub_cancel' h₃).symm l
          (by omega) hl'
        exact ⟨θ, Setoid.trans' _ hφv hθ, hθ'⟩
  have key : ∀ φ ψ χ : Q.Crossing, ∀ p q, circleSetoid Q.endPerm Q.sidePerm φ ψ →
      circleSetoid Q.endPerm Q.sidePerm ψ χ → φ.OnEdge p q → ψ.OnEdge p q → χ.OnEdge p q →
      φ.switchIndex p q < ψ.switchIndex p q → ψ.switchIndex p q < χ.switchIndex p q → False := by
    intro φ ψ χ p q h h' hφ hψ hχ hlt hlt'
    obtain ⟨u, v, huv, hut, -, hu, -, h₁, h₂, h₃⟩ := exists_isTurn_of_sameCurve h hφ hψ hlt
    obtain ⟨u', v', huv', -, -, -, hv', h₁', h₂', h₃'⟩ :=
      exists_isTurn_of_sameCurve h' hψ hχ hlt'
    have hv'u : circleSetoid Q.endPerm Q.sidePerm u v' :=
      Setoid.trans' _ (hone _ _ _ _ huv huv') huv'.1
    obtain ⟨θ₁, e₁, hθ₁, i₁⟩ := fill _ u v' u v p q huv (Setoid.refl' _ u) hv'u hu hv'
      (Nat.add_sub_cancel' (by omega : u.switchIndex p q ≤ v'.switchIndex p q)).symm
      (u.switchIndex p q + 1) (by omega) (by omega)
    obtain ⟨θ₂, e₂, hθ₂, i₂⟩ := fill _ u v' u v p q huv (Setoid.refl' _ u) hv'u hu hv'
      (Nat.add_sub_cancel' (by omega : u.switchIndex p q ≤ v'.switchIndex p q)).symm
      (u.switchIndex p q + 2) (by omega) (by omega)
    exact hadj u θ₁ θ₂ ⟨e₁, p, q, hu, hθ₁, i₁⟩
      ⟨Setoid.trans' _ (Setoid.symm' _ e₁) e₂, p, q, hθ₁, hθ₂, by omega⟩ p q hu hθ₁ hθ₂ i₁
      (by omega)
  intro φ ψ χ p q h h' hφ hψ hχ
  by_contra hne
  simp only [not_or] at hne
  have hψχ := Setoid.trans' _ (Setoid.symm' _ h) h'
  rcases lt_or_gt_of_ne hne.1 with a | a <;> rcases lt_or_gt_of_ne hne.2.1 with b | b <;>
    rcases lt_or_gt_of_ne hne.2.2 with c | c
  all_goals first
    | omega
    | exact key φ ψ χ p q h hψχ hφ hψ hχ a c
    | exact key φ χ ψ p q h' (Setoid.symm' _ hψχ) hφ hχ hψ b c
    | exact key ψ φ χ p q (Setoid.symm' _ h) h' hψ hφ hχ a b
    | exact key ψ χ φ p q hψχ (Setoid.symm' _ h') hψ hχ hφ c b
    | exact key χ φ ψ p q (Setoid.symm' _ h') h hχ hφ hψ b a
    | exact key χ ψ φ p q (Setoid.symm' _ hψχ) (Setoid.symm' _ h) hχ hψ hφ c a

include hone hadj in
/-- **Only the curve of the turns meets an edge twice.** -/
theorem sameCurve_of_crossesTwice_of_isTurn (hn : Q.HasNoReturn) {φ ψ χ ω : Q.Crossing}
    (h : Q.CrossesTwice φ ψ) (hχ : Q.IsTurn χ ω) :
    circleSetoid Q.endPerm Q.sidePerm φ χ := by
  have h3 := hasNoTriple_of_isTurn hone hadj
  obtain ⟨hc, p, q, hφ, hψ, hne⟩ := h
  set t := φ.tetrahedron with ht
  obtain ⟨r, cr, hjoin, hmin, hr, hend⟩ := exists_arcSetoid hn t
  -- a crossing and the end of its arc
  have hback : ∀ {θ : Q.Crossing} {a b : Fin 4} (hθt : θ.tetrahedron = t), θ.OnEdge a b →
      circleSetoid Q.endPerm Q.sidePerm (cr (θ.arc hn hθt)) θ := by
    intro θ a b hθt hθ
    obtain ⟨he, hi⟩ := hθ.arc_endsOn hn hθt
    obtain ⟨θ', hθ't, hθ'e, hθ'i, hθ'c⟩ := hend _ a b he
    exact Setoid.trans' _ hθ'c (hθ'e.sameCurve hθ (hθt.trans hθ't.symm) (hθ'i.trans hi))
  -- a turn in the tetrahedron
  obtain ⟨u, v, huv, hut, hu⟩ : ∃ u v, Q.IsTurn u v ∧ u.tetrahedron = t ∧ u.OnEdge p q := by
    rcases hne.lt_or_gt with e | e
    · obtain ⟨u, v, huv, hut, -, hu, -⟩ := exists_isTurn_of_sameCurve hc hφ hψ e
      exact ⟨u, v, huv, hut, hu⟩
    · obtain ⟨u, v, huv, hut, -, hu, -⟩ :=
        exists_isTurn_of_sameCurve (Setoid.symm' _ hc) hψ hφ e
      exact ⟨u, v, huv, hut.trans (conn_of_sameCurve hc).1, hu⟩
  have hψt : ψ.tetrahedron = t := (conn_of_sameCurve hc).1
  have hrel := rel_of_forall_between (hn.isArcBalanced t) hjoin hmin ?_ (u.arc hn hut) ?_
    ((hr _ _).2 (Setoid.trans' _ (hback rfl hφ) (Setoid.trans' _ hc
      (Setoid.symm' _ (hback hψt hψ))))) (hφ.arc_endsOn hn rfl).1 (hψ.arc_endsOn hn hψt).1
    (by rw [(hφ.arc_endsOn hn rfl).2, (hψ.arc_endsOn hn hψt).2]; exact hne)
  · refine Setoid.trans' _ (Setoid.symm' _ (hback rfl hφ)) (Setoid.trans' _ ((hr _ _).1 hrel)
      (Setoid.trans' _ (hback hut hu) (hone _ _ _ _ huv hχ)))
  · intro α a b β γ δ hβ hγ hδ heβ heγ heδ
    obtain ⟨φ', hφt, hφe, hφi, hφc⟩ := hend β a b heβ
    obtain ⟨ψ', -, hψe, hψi, hψc⟩ := hend γ a b heγ
    obtain ⟨χ', -, hχe, hχi, hχc⟩ := hend δ a b heδ
    rw [← hφi, ← hψi, ← hχi]
    exact h3 φ' ψ' χ' a b
      (Setoid.trans' _ (Setoid.symm' _ hφc) (Setoid.trans' _
        ((hr β γ).1 (Setoid.trans' r (Setoid.symm' r hβ) hγ)) hψc))
      (Setoid.trans' _ (Setoid.symm' _ hφc) (Setoid.trans' _
        ((hr β δ).1 (Setoid.trans' r (Setoid.symm' r hβ) hδ)) hχc)) hφe hψe hχe
  · intro α β a b hαβ hα hβ hlt
    obtain ⟨φ', hφt, hφe, hφi, hφc⟩ := hend α a b hα
    obtain ⟨ψ', -, hψe, hψi, hψc⟩ := hend β a b hβ
    obtain ⟨x, y, hxy, hxt, hyt, hx, hy, h₁, h₂, h₃⟩ := exists_isTurn_of_sameCurve
      (Setoid.trans' _ (Setoid.symm' _ hφc) (Setoid.trans' _ ((hr α β).1 hαβ) hψc)) hφe hψe
      (by omega)
    have hxt' : x.tetrahedron = t := hxt.trans hφt
    have hyt' : y.tetrahedron = t := hyt.trans hφt
    refine ⟨x.arc hn hxt', y.arc hn hyt', (hr _ _).2 (Setoid.trans' _ (hback hut hu)
      (Setoid.trans' _ (hone _ _ _ _ huv hxy) (Setoid.symm' _ (hback hxt' hx)))),
      (hr _ _).2 (Setoid.trans' _ (hback hxt' hx) (Setoid.trans' _ hxy.1
        (Setoid.symm' _ (hback hyt' hy)))), (hx.arc_endsOn hn hxt').1, (hy.arc_endsOn hn hyt').1,
      ?_, ?_, ?_⟩ <;>
    · have := (hx.arc_endsOn hn hxt').2
      have := (hy.arc_endsOn hn hyt').2
      omega

end State

end NormalSurfaces
