import Canon.Other.Proofs.Knot.Tangle.Projection
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeIso

/-!
# Codes of tangle projections

The code of a projection is unique up to isomorphism, a code isomorphic to a projection code is
one too, and isotopic tangles have the same codes. A code without boundary points is a projection
code of a link in the slab exactly when it is one of the link turned towards the eye.
-/

noncomputable section

open Set

namespace Canon

namespace Tangle

variable {n m : ℕ} {T : Tangle n m}

lemma boundaryParam_mem_domain (T : Tangle n m) (i : Fin (n + m)) :
    (T.boundaryParam i).2 ∈ T.domain (T.boundaryParam i).1 := by
  simp only [boundaryParam, domain, Sum.elim_inl]
  generalize (T.endpoint.symm _).2 = b
  fin_cases b <;> simp

lemma boundaryParam_injective (T : Tangle n m) : Function.Injective T.boundaryParam := by
  intro i j h
  simp only [boundaryParam, Prod.mk.injEq, Sum.inl.injEq, Nat.cast_inj] at h
  exact (stripBoundaryEquiv n m).symm.injective
    (T.endpoint.symm.injective (Prod.ext h.1 (Fin.ext h.2)))

lemma tangleBoundaryPoint_shadow_injective {p q : Fin n ⊕ Fin m}
    (h₀ : tangleBoundaryPoint p 0 = tangleBoundaryPoint q 0)
    (h₂ : tangleBoundaryPoint p 2 = tangleBoundaryPoint q 2) : p = q := by
  rcases p with i | i <;> rcases q with j | j <;>
    simp [tangleBoundaryPoint, Fin.val_inj] at h₀ h₂ <;> rw [h₀]

/-- An end of an arc is no double point. -/
lemma not_isDoublePoint_boundaryParam (T : Tangle n m) (i : Fin (n + m)) :
    ¬ T.IsDoublePoint (T.boundaryParam i) := by
  rintro ⟨⟨c, t⟩, ht, hne, hm⟩
  set p := T.endpoint.symm ((stripBoundaryEquiv n m).symm i) with hp
  have hz : T.arc p.1 ((p.2 : ℕ) : ℝ) 2 = 0 ∨ T.arc p.1 ((p.2 : ℕ) : ℝ) 2 = 1 := by
    rw [T.arc_endpoint]
    rcases T.endpoint (p.1, p.2) with j | j <;> simp [tangleBoundaryPoint]
  have hm0 : T.curve c t 0 = T.arc p.1 ((p.2 : ℕ) : ℝ) 0 := congrArg Prod.fst hm
  have hm2 : T.curve c t 2 = T.arc p.1 ((p.2 : ℕ) : ℝ) 2 := congrArg Prod.snd hm
  rcases c with j | j
  · obtain ⟨b', rfl⟩ : ∃ b' : Fin 2, t = ((b' : ℕ) : ℝ) := by
      by_contra hn
      push Not at hn
      have := T.arc_mem_slab j t
        ⟨lt_of_le_of_ne ht.1 fun e => hn 0 (by simp [← e]),
          lt_of_le_of_ne ht.2 fun e => hn 1 (by simp [e])⟩
      change T.arc j t 2 = _ at hm2
      rw [hm2] at this
      rcases hz with h | h <;> simp [h] at this
    change T.arc j _ 0 = _ at hm0
    change T.arc j _ 2 = _ at hm2
    rw [T.arc_endpoint, T.arc_endpoint] at hm0 hm2
    have e := T.endpoint.injective (tangleBoundaryPoint_shadow_injective hm0 hm2)
    refine hne ⟨?_, 0, ?_⟩
    · simpa [boundaryParam, ← hp] using (Prod.ext_iff.1 e).1
    · simpa [boundaryParam, ← hp] using congrArg Fin.val (Prod.ext_iff.1 e).2.symm
  · have := T.circle_mem_slab j t
    change T.circle j t 2 = _ at hm2
    rw [hm2] at this
    rcases hz with h | h <;> simp [h] at this

lemma curve_inr_add_int (T : Tangle n m) (i : Fin T.numCircles) (t : ℝ) (k : ℤ) :
    T.curve (Sum.inr i) (t + k) = T.curve (Sum.inr i) t := by
  have := (T.periodic_circle i).sub_int_mul_eq (x := t + k) k
  simpa [curve] using this.symm

lemma isDoublePoint_add_int (T : Tangle n m) (i : Fin T.numCircles) (t : ℝ) (k : ℤ) :
    T.IsDoublePoint (Sum.inr i, t + k) ↔ T.IsDoublePoint (Sum.inr i, t) := by
  have key : ∀ (t : ℝ) (k : ℤ), T.IsDoublePoint (Sum.inr i, t) →
      T.IsDoublePoint (Sum.inr i, t + k) := by
    rintro t k ⟨q, hq, hne, hm⟩
    refine ⟨q, hq, fun ⟨e, l, hl⟩ => hne ⟨e, l - k, ?_⟩, ?_⟩
    · dsimp only at hl ⊢
      push_cast
      linarith
    · simpa [Meets, shadow, curve_inr_add_int] using hm
  refine ⟨fun h => ?_, key t k⟩
  simpa using key _ (-k) h

/-- Parameters in the domain that differ by a whole number, zero on arcs, are equal. -/
lemma eq_of_mem_domain {c : T.Component} {s t : ℝ} {k : ℤ} (hs : s ∈ T.domain c)
    (ht : t ∈ T.domain c) (h : s = t + k) (hk : ∀ a, c = Sum.inl a → k = 0) : s = t := by
  rcases c with a | i
  · simpa [hk a rfl] using h
  · simp only [domain, Sum.elim_inr, mem_Ico] at hs ht
    have h₁ := Int.cast_lt.1 (show (k : ℝ) < ((1 : ℤ) : ℝ) by push_cast; linarith)
    have h₂ := Int.cast_lt.1 (show ((-1 : ℤ) : ℝ) < k by push_cast; linarith)
    obtain rfl : k = 0 := by omega
    simpa using h

/-- An isotopy of tangles joins the same boundary points, in the same direction. -/
lemma IsIsotopic.exists_endpoint_eq {T' : Tangle n m} (h : T.IsIsotopic T') :
    ∃ e : Fin T.numArcs ≃ Fin T'.numArcs, ∀ i b, T'.endpoint (e i, b) = T.endpoint (i, b) := by
  obtain ⟨e, -, ψ, g, -, hfix, ha, -⟩ := h
  refine ⟨e, fun i b => ?_⟩
  have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
  have hg : (g i).toFun ((b : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by
    fin_cases b <;> simp [(g i).map_zero, (g i).map_one]
  have h := ha i _ hb
  rw [hg, T.arc_endpoint, T'.arc_endpoint,
    hfix 1 _ (by cases T.endpoint (i, b) <;> simp [tangleBoundaryPoint])] at h
  exact (tangleBoundaryPoint_shadow_injective
    (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h)
    (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h)).symm

/-- An isotopy carries the ends to the ends. -/
lemma IsIsotopic.exists_boundaryParam_eq {T' : Tangle n m} (h : T.IsIsotopic T') :
    ∃ e : T.Component → T'.Component, Function.Injective e ∧
      ∀ i, T'.boundaryParam i = (e (T.boundaryParam i).1, (T.boundaryParam i).2) := by
  obtain ⟨e, he⟩ := h.exists_endpoint_eq
  obtain ⟨-, f, -⟩ := h
  refine ⟨Sum.map e f, Sum.map_injective.2 ⟨e.injective, f.injective⟩, fun i => ?_⟩
  have : T'.endpoint.symm ((stripBoundaryEquiv n m).symm i) =
      (e (T.endpoint.symm ((stripBoundaryEquiv n m).symm i)).1,
        (T.endpoint.symm ((stripBoundaryEquiv n m).symm i)).2) := by
    rw [Equiv.symm_apply_eq, he, Prod.mk.eta, Equiv.apply_symm_apply]
  simp [boundaryParam, this]

end Tangle

namespace VirtualTangleDiagram

variable {n m : ℕ} {D D' : VirtualTangleDiagram (n + m)} {T : Tangle n m}

/-- The parameter of a place of a code, given the parameters of the branches at the crossings. -/
def placeParam (D : VirtualTangleDiagram (n + m)) (T : Tangle n m)
    (strand : Fin D.numCrossings × Bool → T.Component × ℝ) :
    (Fin D.numCrossings × Fin 4) ⊕ Fin (n + m) → T.Component × ℝ :=
  Sum.elim (fun y => strand (y.1, decide ((y.2 : ℕ) % 2 = 1))) T.boundaryParam

lemma isOutgoing_edge (D : VirtualTangleDiagram (n + m))
    (x : (Fin D.numCrossings × Fin 4) ⊕ Fin (n + m)) :
    D.isOutgoing (D.edge x) = !D.isOutgoing x :=
  D.edge_outgoing x

/-- A place is determined by its parameter and whether an edge leaves there. -/
lemma place_ext {strand : Fin D.numCrossings × Bool → T.Component × ℝ}
    (hinj : Function.Injective strand) (hdp : ∀ x, T.IsDoublePoint (strand x))
    {x y : (Fin D.numCrossings × Fin 4) ⊕ Fin (n + m)}
    (h : D.placeParam T strand x = D.placeParam T strand y)
    (ho : D.isOutgoing x = D.isOutgoing y) : x = y := by
  rcases x with ⟨c, s⟩ | i <;> rcases y with ⟨c', s'⟩ | j <;>
    simp only [placeParam, Sum.elim_inl, Sum.elim_inr] at h
  · obtain ⟨rfl, hs⟩ := Prod.ext_iff.1 (hinj h)
    simp only [isOutgoing, Sum.elim_inl] at ho
    cases hp : D.isPositive c <;> rw [hp] at ho <;> fin_cases s <;> fin_cases s' <;>
      simp_all
  · exact absurd (h ▸ hdp _) (T.not_isDoublePoint_boundaryParam j)
  · exact absurd (h ▸ hdp _) (T.not_isDoublePoint_boundaryParam i)
  · rw [T.boundaryParam_injective h]

/-- Two ways from one parameter to the next double point or end arrive together. -/
lemma delta_eq {c : T.Component} {t δ δ' : ℝ} {p q : T.Component × ℝ} {k l : ℤ}
    (hp : p.2 ∈ T.domain p.1) (hq : q.2 ∈ T.domain q.1) (hpc : p.1 = c) (hqc : q.1 = c)
    (hp' : T.IsDoublePoint p ∨ ∃ i, p = T.boundaryParam i)
    (hδ : 0 < δ) (ht : t ∈ T.domain c) (e : t + δ = p.2 + k) (e' : t + δ' = q.2 + l)
    (hk : ∀ a, c = Sum.inl a → k = 0) (hl : ∀ a, c = Sum.inl a → l = 0)
    (h' : ∀ u ∈ Ioo t (t + δ'), ¬ T.IsDoublePoint (c, u)) : δ' ≤ δ := by
  by_contra hlt
  obtain ⟨pc, pt⟩ := p
  dsimp only at hpc e hp
  subst hpc
  rcases pc with a | i
  · simp only [hk a rfl, Int.cast_zero, add_zero] at e
    have hnd := h' (t + δ) ⟨by linarith, by linarith⟩
    rw [e] at hnd
    rcases hp' with hdp | ⟨j, hj⟩
    · exact hnd hdp
    · simp only [Tangle.boundaryParam, Prod.mk.injEq, Sum.inl.injEq] at hj
      simp only [Tangle.domain, Sum.elim_inl, mem_Icc] at hp ht
      obtain ⟨qc, qt⟩ := q
      dsimp only at hqc e' hq
      subst hqc
      simp only [hl a rfl, Int.cast_zero, add_zero] at e'
      simp only [Tangle.domain, Sum.elim_inl, mem_Icc] at hq
      revert hj
      generalize (T.endpoint.symm _).2 = b
      fin_cases b <;> intro hj <;> simp at hj <;> linarith [hj.2]
  · rcases hp' with hdp | ⟨j, hj⟩
    · refine h' (t + δ) ⟨by linarith, by linarith⟩ ?_
      rw [e]
      exact (T.isDoublePoint_add_int i _ k).2 hdp
    · simp [Tangle.boundaryParam] at hj

/-- The crossings of two lists of the branches of one generic projection correspond. -/
theorem exists_crossingEquiv (hg : T.IsGeneric) {k l : ℕ}
    {s : Fin k × Bool → T.Component × ℝ} {s' : Fin l × Bool → T.Component × ℝ}
    (hinj : Function.Injective s) (hinj' : Function.Injective s') (hrange : range s = range s')
    (hmem : ∀ x, (s x).2 ∈ T.domain (s x).1)
    (hc : ∀ c, T.Meets (s (c, true)) (s (c, false)) ∧ T.IsOver (s (c, true)) (s (c, false)))
    (hc' : ∀ c, T.Meets (s' (c, true)) (s' (c, false)) ∧
      T.IsOver (s' (c, true)) (s' (c, false))) :
    ∃ e : Fin k ≃ Fin l, ∀ c b, s' (e c, b) = s (c, b) := by
  have hmem' : ∀ x, (s' x).2 ∈ T.domain (s' x).1 := fun x => by
    obtain ⟨y, hy⟩ := hrange.symm.le ⟨x, rfl⟩
    exact hy ▸ hmem y
  have hmatch : ∀ c, ∃ c', s' (c', true) = s (c, true) ∧ s' (c', false) = s (c, false) := by
    intro c
    obtain ⟨⟨c', b'⟩, e⟩ := hrange.le ⟨(c, true), rfl⟩
    obtain ⟨hm, hov⟩ := hc c
    obtain ⟨hm', hov'⟩ := hc' c'
    cases b'
    · rw [e] at hm' hov'
      rcases hg.double _ _ _ (hmem (c, true)) (hmem (c, false)) (hmem' (c', true)) hm hm'.symm
        with h | h | h
      · exact absurd h (hinj.ne (by simp))
      · exact absurd h (e ▸ hinj'.ne (by simp))
      · rw [← h] at hov'
        exact absurd hov hov'.le.not_gt
    · refine ⟨c', e, ?_⟩
      rw [e] at hm'
      rcases hg.double _ _ _ (hmem (c, true)) (hmem (c, false)) (hmem' (c', false)) hm hm'
        with h | h | h
      · exact absurd h (hinj.ne (by simp))
      · exact absurd h (e ▸ hinj'.ne (by simp))
      · exact h.symm
  choose f hft hff using hmatch
  have hfinj : Function.Injective f := fun a b h => by
    simpa using hinj ((hft a).symm.trans ((congrArg (fun c => s' (c, true)) h).trans (hft b)))
  have hfsurj : Function.Surjective f := by
    intro c'
    obtain ⟨⟨c, b⟩, hb⟩ := hrange.symm.le ⟨(c', true), rfl⟩
    cases b
    · simpa using hinj' ((hff c).trans hb)
    · exact ⟨c, by simpa using hinj' ((hft c).trans hb)⟩
  refine ⟨Equiv.ofBijective f ⟨hfinj, hfsurj⟩, fun c b => ?_⟩
  cases b
  exacts [hff c, hft c]

/-- The code of a tangle with a generic projection is unique up to isomorphism. -/
theorem IsProjectionOf.isIso (h : D.IsProjectionOf T) (h' : D'.IsProjectionOf T) :
    D.IsIso D' := by
  obtain ⟨hg, s, hinj, hrange, hcross, hin, hedge, hfree⟩ := h
  obtain ⟨-, s', hinj', hrange', hcross', hin', hedge', hfree'⟩ := h'
  have hdp : ∀ x, (s x).2 ∈ T.domain (s x).1 ∧ T.IsDoublePoint (s x) := fun x =>
    (hrange _).1 ⟨x, rfl⟩
  have hdp' : ∀ x, (s' x).2 ∈ T.domain (s' x).1 ∧ T.IsDoublePoint (s' x) := fun x =>
    (hrange' _).1 ⟨x, rfl⟩
  obtain ⟨e, hs⟩ := exists_crossingEquiv hg hinj hinj'
    (Set.ext fun p => (hrange p).trans (hrange' p).symm) (fun x => (hdp x).1)
    (fun c => ⟨(hcross c).1, (hcross c).2.1⟩) fun c => ⟨(hcross' c).1, (hcross' c).2.1⟩
  have hpos : ∀ c, D'.isPositive (e c) = D.isPositive c := fun c => by
    rw [Bool.eq_iff_iff, (hcross c).2.2, (hcross' (e c)).2.2, hs, hs]
  have hinw : D.isInward = D'.isInward := funext fun i => by
    rw [Bool.eq_iff_iff, hin i, hin' i]
  have hcirc : ∀ a : T.Component, (∀ x, (s x).1 ≠ a) ↔ ∀ x, (s' x).1 ≠ a := fun a => by
    refine ⟨fun H x hx => ?_, fun H x hx => ?_⟩
    · obtain ⟨y, hy⟩ := (hrange _).2 (hdp' x)
      exact H y (by rw [hy, hx])
    · obtain ⟨y, hy⟩ := (hrange' _).2 (hdp x)
      exact H y (by rw [hy, hx])
  refine ⟨?_, hinw, e, hpos, ?_⟩
  · rw [hfree, hfree']
    exact congrArg _ (by simp only [hcirc])
  set φ := Sum.map (Prod.map e id) (id : Fin (n + m) → Fin (n + m)) with hφ
  have hpar : ∀ x, D'.placeParam T s' (φ x) = D.placeParam T s x := by
    rintro (⟨c, b⟩ | i)
    · exact hs c _
    · rfl
  have hout : ∀ x, D'.isOutgoing (φ x) = D.isOutgoing x := by
    rintro (⟨c, b⟩ | i)
    · simp [φ, isOutgoing, hpos]
    · simp [φ, isOutgoing, hinw]
  have hmem : ∀ (E : VirtualTangleDiagram (n + m))
      (r : Fin E.numCrossings × Bool → T.Component × ℝ),
      (∀ x, (r x).2 ∈ T.domain (r x).1 ∧ T.IsDoublePoint (r x)) → ∀ x,
      (E.placeParam T r x).2 ∈ T.domain (E.placeParam T r x).1 ∧
        (T.IsDoublePoint (E.placeParam T r x) ∨ ∃ i, E.placeParam T r x = T.boundaryParam i) := by
    rintro E r hr (⟨c, b⟩ | i)
    · exact ⟨(hr _).1, Or.inl (hr _).2⟩
    · exact ⟨T.boundaryParam_mem_domain i, Or.inr ⟨i, rfl⟩⟩
  have key : ∀ x, D.isOutgoing x = true → φ (D.edge x) = D'.edge (φ x) := by
    intro x hx
    obtain ⟨h₁, δ, k, hδ, -, hk, hk0, hno⟩ : (D.placeParam T s (D.edge x)).1 =
        (D.placeParam T s x).1 ∧ ∃ (δ : ℝ) (k : ℤ), 0 < δ ∧ δ ≤ 1 ∧
          (D.placeParam T s x).2 + δ = (D.placeParam T s (D.edge x)).2 + k ∧
          (∀ a, (D.placeParam T s x).1 = Sum.inl a → k = 0) ∧
          ∀ u ∈ Ioo (D.placeParam T s x).2 ((D.placeParam T s x).2 + δ),
            ¬ T.IsDoublePoint ((D.placeParam T s x).1, u) := hedge x hx
    obtain ⟨h₁', δ', k', hδ', -, hk', hk0', hno'⟩ : (D'.placeParam T s' (D'.edge (φ x))).1 =
        (D'.placeParam T s' (φ x)).1 ∧ ∃ (δ : ℝ) (k : ℤ), 0 < δ ∧ δ ≤ 1 ∧
          (D'.placeParam T s' (φ x)).2 + δ = (D'.placeParam T s' (D'.edge (φ x))).2 + k ∧
          (∀ a, (D'.placeParam T s' (φ x)).1 = Sum.inl a → k = 0) ∧
          ∀ u ∈ Ioo (D'.placeParam T s' (φ x)).2 ((D'.placeParam T s' (φ x)).2 + δ),
            ¬ T.IsDoublePoint ((D'.placeParam T s' (φ x)).1, u) :=
      hedge' (φ x) (by rw [hout, hx])
    rw [hpar x] at h₁' hk' hk0' hno'
    obtain ⟨hy, hy'⟩ := hmem D s hdp (D.edge x)
    obtain ⟨hz, hz'⟩ := hmem D' s' hdp' (D'.edge (φ x))
    have ht := (hmem D s hdp x).1
    have hδδ : δ = δ' := le_antisymm
      (delta_eq hz hy h₁' h₁ hz' hδ' ht hk' hk hk0' hk0 hno)
      (delta_eq hy hz h₁ h₁' hy' hδ ht hk hk' hk0 hk0' hno')
    refine place_ext hinj' (fun x => (hdp' x).2) ?_ ?_
    · rw [hpar]
      refine Prod.ext (h₁.trans h₁'.symm) (Tangle.eq_of_mem_domain (k := k' - k) hy ?_ ?_ ?_)
      · rw [h₁, ← h₁']
        exact hz
      · push_cast
        linarith
      · intro a ha
        rw [hk0 a (h₁ ▸ ha), hk0' a (h₁ ▸ ha), sub_zero]
    · rw [hout, isOutgoing_edge, isOutgoing_edge, hout]
  intro x
  by_cases hx : D.isOutgoing x = true
  · exact key x hx
  · have hx' : D.isOutgoing (D.edge x) = true := by
      rw [isOutgoing_edge]
      simpa using hx
    have h2 := key _ hx'
    rw [D.edge_edge] at h2
    show φ (D.edge x) = D'.edge (φ x)
    rw [h2, D'.edge_edge]

/-- A code isomorphic to the code of a projection is one as well. -/
theorem IsProjectionOf.of_isIso (h : D.IsProjectionOf T) (hi : D.IsIso D') :
    D'.IsProjectionOf T := by
  obtain ⟨hg, s, hinj, hrange, hcross, hin, hedge, hfree⟩ := h
  obtain ⟨hf, hinw, e, hpos, he⟩ := hi
  refine ⟨hg, fun x => s (e.symm x.1, x.2), fun x y hxy => ?_, fun p => ?_, fun c => ?_,
    fun i => hinw ▸ hin i, ?_, ?_⟩
  · simpa [Prod.ext_iff] using hinj hxy
  · rw [← hrange p]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨⟨c, b⟩, rfl⟩; exact ⟨(e c, b), by simp⟩
  · rw [show D'.isPositive c = D.isPositive (e.symm c) by rw [← hpos, Equiv.apply_symm_apply]]
    exact hcross _
  · intro pos x hx
    obtain ⟨y, rfl⟩ : ∃ y, Sum.map (Prod.map e id) id y = x := by
      rcases x with ⟨c, b⟩ | i
      · exact ⟨Sum.inl (e.symm c, b), by simp⟩
      · exact ⟨Sum.inr i, rfl⟩
    have hp : ∀ z, pos (Sum.map (Prod.map e id) id z) = D.placeParam T s z := by
      rintro (⟨c, b⟩ | i)
      · simp [pos, placeParam]
      · rfl
    have hy : D.isOutgoing y = true := by
      rcases y with ⟨c, b⟩ | i
      · simpa [isOutgoing, hpos] using hx
      · simpa [isOutgoing, hinw] using hx
    rw [← he, hp, hp]
    exact hedge y hy
  · rw [← hf, hfree]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    exact ⟨fun H x => H _, fun H x => by simpa using H (e x.1, x.2)⟩

/-- A projection code represents its tangle. -/
theorem IsProjectionOf.represents (h : D.IsProjectionOf T) : D.Represents T :=
  ⟨T, Tangle.isIsotopic_refl T, h⟩

/-- Isotopic tangles are represented by the same codes. -/
theorem represents_iff_of_isIsotopic {T' : Tangle n m} (h : T.IsIsotopic T') :
    D.Represents T ↔ D.Represents T' :=
  ⟨fun ⟨S, hS, hD⟩ => ⟨S, h.symm.trans hS, hD⟩, fun ⟨S, hS, hD⟩ => ⟨S, h.trans hS, hD⟩⟩

/-- A code isomorphic to a code of a tangle is one as well. -/
theorem Represents.of_isIso (h : D.Represents T) (hi : D.IsIso D') : D'.Represents T :=
  let ⟨S, hS, hD⟩ := h
  ⟨S, hS, hD.of_isIso hi⟩

/-- A boundary point of a code of a tangle is inward exactly at the start of an arc. -/
theorem Represents.isInward_iff (h : D.Represents T) (i : Fin (n + m)) :
    D.isInward i = true ↔ (T.boundaryParam i).2 = 0 := by
  obtain ⟨S, hS, -, -, -, -, -, hin, -⟩ := h
  obtain ⟨e, -, he⟩ := hS.exists_boundaryParam_eq
  rw [hin, he]

end VirtualTangleDiagram

namespace UnorientedVirtualTangleDiagram

variable {n m : ℕ}

/-- An oriented code of a tangle, with its orientation forgotten, represents it. -/
theorem represents_toUnoriented {D : VirtualTangleDiagram (n + m)} {T : Tangle n m}
    (h : D.Represents T) : D.toUnorientedVirtualTangleDiagram.Represents T := by
  refine ⟨D, UnorientedVirtualTangleDiagram.isIso_refl _, fun _ => false, fun _ => false, ?_⟩
  refine (VirtualTangleDiagram.represents_iff_of_isIsotopic ?_).2 h
  exact ⟨Equiv.refl _, Equiv.refl _, .refl, fun _ => .id, fun _ => .id, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- An unoriented code represents a tangle with some components reversed when it represents the
tangle. -/
theorem Represents.reverseComponents {D : UnorientedVirtualTangleDiagram (n + m)} {T : Tangle n m}
    (h : D.Represents T) (r : Fin T.numArcs → Bool) (s : Fin T.numCircles → Bool) :
    D.Represents (T.reverseComponents r s) := by
  obtain ⟨E, hE, r₀, s₀, hR⟩ := h
  refine ⟨E, hE, fun i => xor (r i) (r₀ i), fun i => xor (s i) (s₀ i),
    (VirtualTangleDiagram.represents_iff_of_isIsotopic ?_).2 hR⟩
  refine ⟨Equiv.refl _, Equiv.refl _, .refl, fun _ => .id, fun _ => .id, fun _ _ _ => rfl,
    fun i t _ => ?_, fun i t => ?_⟩
  · show (if xor (r i) (r₀ i) then if r i then T.arc i (1 - (1 - t)) else T.arc i (1 - t)
      else if r i then T.arc i (1 - t) else T.arc i t) =
        if r₀ i then T.arc i (1 - t) else T.arc i t
    cases hr : r i <;> cases hr₀ : r₀ i <;> simp
  · show (if xor (s i) (s₀ i) then if s i then T.circle i (- -t) else T.circle i (-t)
      else if s i then T.circle i (-t) else T.circle i t) =
        if s₀ i then T.circle i (-t) else T.circle i t
    cases hs : s i <;> cases hs₀ : s₀ i <;> simp

end UnorientedVirtualTangleDiagram

end Canon
