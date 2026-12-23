/-
The flow across the boundary of a tubular neighbourhood.
-/
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.Manifold3.TubularBoundaryCover
import Canon.Lemmas.TopManifold.ExtendBoundaryIsotopy
import Canon.Lemmas.TopManifold.ProdSlice

/-!
# The flow across the boundary of a tubular neighbourhood

Let `D` be the boundary of a tubular neighbourhood of a surface `S`
(`Manifold3.IsTubularBoundary`).  The segments from `S` to `D` and the outer collar of `D`, drawn
back so that it ends inside the collar, fit together to a flow from `S` across `D`.

## Main definitions

* `Manifold3.TubularBoundary.Flow`: a flow from `S` at the time `0` through `D` at the time `1`.
* `Manifold3.TubularBoundary.Flow.move`: the map of the space that moves points along the flow by a
  change of time.

## Main results

* `Manifold3.TubularBoundary.nonempty_flow`: in a metrizable space there is a flow.
* `Manifold3.IsTubularBoundary.isProperSubmanifold`: the boundary of a tubular neighbourhood of a
  properly embedded surface of a 3-manifold is a properly embedded surface.
-/

open Set Topology unitInterval

namespace Manifold3.TubularBoundary

variable {M : Type*} [TopologicalSpace M] {S D : Set M}

/-- A flow from a set `S` across the boundary `D` of a tubular neighbourhood of `S`: the segment
of a point `x` of `D` leaves `S` at time `0`, passes through `x` at time `1` and ends at
time `2` outside the neighbourhood. -/
structure Flow (S D : Set M) where
  /-- the exchange of the two ends of the fibres -/
  τ : D → D
  /-- the segments -/
  k : D × ℝ → M
  continuous : Continuous k
  isClosed_image : ∀ C ⊆ (univ : Set D) ×ˢ Icc (0 : ℝ) 2, IsClosed C → IsClosed (k '' C)
  apply_one : ∀ x, k (x, 1) = x
  eq_iff : ∀ x y, ∀ s ∈ Icc (0 : ℝ) 2, ∀ t ∈ Icc (0 : ℝ) 2,
    k (x, s) = k (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x))
  range_zero : range (fun x => k (x, 0)) = S
  isOpen_image : IsOpen (k '' univ ×ˢ Ico 0 2)

/-- The boundary of a tubular neighbourhood in a metrizable space has a flow across it. -/
theorem nonempty_flow [TopologicalSpace.MetrizableSpace M] (h : IsTubularBoundary S D) :
    Nonempty (Flow S D) := by
  obtain ⟨τ, h, hτ, hfix, hh, hcl, h1, hinj, hS, hfr, g, hg, hgcl, hginj, hg0, hgh, hgD⟩ := h
  set W := range g ∪ range h with hW
  obtain ⟨ε, hε0, -, hεW⟩ := TopManifold.exists_collar_height (Y := D) (Z := (interior W)ᶜ)
    (k := ⟨g, hg⟩) hg0 isOpen_interior.isClosed_compl
  have hε : ∀ x : D, 0 < (ε x : ℝ) := fun x => by
    refine lt_of_le_of_ne (ε x).2.1 fun he => ?_
    exact (hε0 x).1 (Subtype.ext he.symm) (hgD x.2)
  have hgW : ∀ (x : D) (s : I), s ≤ ε x → g (x, s) ∈ interior W := fun x s hs => by
    by_contra hn
    exact hεW x s hs hn (hgD x.2)
  have hhW : range h ⊆ interior W := by
    rintro m hm
    by_cases hmD : m ∈ D
    · exact hgD hmD
    · rw [← hfr, frontier, hcl.isClosed_range.closure_eq] at hmD
      exact interior_mono subset_union_right (by_contra fun hn => hmD ⟨hm, hn⟩)
  have hgmem : ∀ (x : D) (s : I), g (x, s) ∈ range h → s = 0 := fun x s hs => by
    have hD : g (x, s) ∈ D := hgh.subset ⟨mem_range_self _, hs⟩
    exact congrArg Prod.snd (hginj (hg0 ⟨_, hD⟩)).symm
  let p : ℝ → I := projIcc 0 1 zero_le_one
  have hp : Continuous p := continuous_projIcc
  have hpc : ∀ s ∈ Icc (0 : ℝ) 1, (p s : ℝ) = s := fun s hs => by
    simp only [p, projIcc_of_mem zero_le_one hs]
  let v : D × ℝ → I := fun q => ε q.1 * p (q.2 - 1)
  have hv : Continuous v := by fun_prop
  have hvc : ∀ (x : D) (s : ℝ), s ∈ Icc (1 : ℝ) 2 → (v (x, s) : ℝ) = ε x * (s - 1) :=
    fun x s hs => by
      show ((ε x : ℝ) * (p (s - 1) : ℝ)) = _
      rw [hpc _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  let k : D × ℝ → M := fun q => if q.2 ≤ 1 then h (q.1, p q.2) else g (q.1, v q)
  have hk1 : ∀ (x : D) (s : ℝ), s ≤ 1 → k (x, s) = h (x, p s) := fun x s hs => if_pos hs
  have hk2 : ∀ (x : D) (s : ℝ), 1 ≤ s → k (x, s) = g (x, v (x, s)) := fun x s hs => by
    rcases hs.eq_or_lt with rfl | hs
    · rw [hk1 x 1 le_rfl, show p 1 = 1 from projIcc_right _, h1,
        show v (x, 1) = 0 from Subtype.ext (by rw [hvc x 1 ⟨le_rfl, one_le_two⟩]; simp), hg0]
    · exact if_neg (not_le.2 hs)
  -- the two kinds of times
  have hinner : ∀ (x : D) (s : I), k (x, s) = h (x, s) := fun x s => by
    rw [hk1 x s s.2.2]
    exact congrArg (fun t => h (x, t)) (Subtype.ext (hpc s s.2))
  have houter : ∀ (x : D) (s : I), s ≤ ε x → k (x, 1 + s / ε x) = g (x, s) := fun x s hs => by
    have hs' : (s : ℝ) / ε x ≤ 1 := (div_le_one (hε x)).2 hs
    have hs0 : 0 ≤ (s : ℝ) / ε x := div_nonneg s.2.1 (hε x).le
    rw [hk2 x _ (by linarith)]
    refine congrArg (fun t => g (x, t)) (Subtype.ext ?_)
    rw [hvc x _ ⟨by linarith, by linarith⟩, add_sub_cancel_left, mul_div_cancel₀ _ (hε x).ne']
  have hvle : ∀ (x : D) (s : ℝ), v (x, s) ≤ ε x := fun x s => by
    show ((ε x : ℝ) * (p (s - 1) : ℝ)) ≤ ε x
    exact mul_le_of_le_one_right (ε x).2.1 (p _).2.2
  have hcont : Continuous k := by
    refine Continuous.if_le (hh.comp (continuous_fst.prodMk (hp.comp continuous_snd)))
      (hg.comp (continuous_fst.prodMk hv)) continuous_snd continuous_const ?_
    rintro ⟨x, s⟩ (rfl : s = 1)
    exact (hk1 x 1 le_rfl).symm.trans (hk2 x 1 le_rfl)
  have hclosed : ∀ C ⊆ (univ : Set D) ×ˢ Icc (0 : ℝ) 2, IsClosed C → IsClosed (k '' C) := by
    intro C hC2 hC
    have hdiv : Continuous fun q : D × I => ((q.1, 1 + (q.2 : ℝ) / ε q.1) : D × ℝ) :=
      continuous_fst.prodMk (continuous_const.add
        ((by fun_prop : Continuous fun q : D × I => (q.2 : ℝ)).div (by fun_prop)
          fun q => (hε q.1).ne'))
    have he : k '' C = h '' {q : D × I | ((q.1, (q.2 : ℝ)) : D × ℝ) ∈ C} ∪
        g '' {q : D × I | q.2 ≤ ε q.1 ∧ ((q.1, 1 + (q.2 : ℝ) / ε q.1) : D × ℝ) ∈ C} := by
      ext m
      constructor
      · rintro ⟨⟨x, s⟩, hs, rfl⟩
        obtain ⟨-, hs0, hs2⟩ := hC2 hs
        rcases le_total s 1 with h | h
        · exact Or.inl ⟨(x, ⟨s, hs0, h⟩), hs, (hinner x ⟨s, hs0, h⟩).symm⟩
        · refine Or.inr ⟨(x, v (x, s)), ⟨hvle x s, ?_⟩, (hk2 x s h).symm⟩
          show ((x, 1 + (v (x, s) : ℝ) / ε x) : D × ℝ) ∈ C
          rw [hvc x s ⟨h, hs2⟩, mul_div_cancel_left₀ _ (hε x).ne', add_sub_cancel]
          exact hs
      · rintro (⟨⟨x, s⟩, hs, rfl⟩ | ⟨⟨x, s⟩, ⟨hs, hs'⟩, rfl⟩)
        · exact ⟨_, hs, hinner x s⟩
        · exact ⟨_, hs', houter x s hs⟩
    rw [he]
    refine (hcl _ (hC.preimage (by fun_prop))).union (hgcl _ ?_)
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter (hC.preimage hdiv)
  refine ⟨⟨τ, k, hcont, hclosed, fun x => ?_, ?_, ?_, ?_⟩⟩
  · exact (hinner x 1).trans (h1 x)
  · intro x y s hs t ht
    have hcase : ∀ (x y : D) (s t : ℝ), s ∈ Icc (0 : ℝ) 2 → t ∈ Icc (0 : ℝ) 2 → s ≤ 1 → 1 < t →
        k (x, s) ≠ k (y, t) := fun x y s t hs ht h h' e => by
      rw [hk1 x s h, hk2 y t h'.le] at e
      have h0 := hgmem y _ ⟨_, e⟩
      have h2 := hvc y t ⟨h'.le, ht.2⟩
      rw [h0] at h2
      exact (mul_pos (hε y) (by linarith : 0 < t - 1)).ne h2
    rcases le_or_gt s 1 with h | h <;> rcases le_or_gt t 1 with h' | h'
    · have e1 : k (x, s) = _ := hinner x ⟨s, hs.1, h⟩
      have e2 : k (y, t) = _ := hinner y ⟨t, ht.1, h'⟩
      rw [e1, e2, hinj]
      simp [Subtype.ext_iff]
    · refine ⟨fun e => absurd e (hcase x y s t hs ht h h'), fun e => ?_⟩
      linarith [e.1]
    · refine ⟨fun e => absurd e.symm (hcase y x t s ht hs h' h), fun e => ?_⟩
      linarith [e.1]
    · rw [hk2 x s h.le, hk2 y t h'.le]
      constructor
      · intro e
        obtain ⟨rfl, e2⟩ := Prod.ext_iff.1 (hginj e)
        have e3 := congrArg (Subtype.val : I → ℝ) e2
        simp only at e3
        rw [hvc x s ⟨h.le, hs.2⟩, hvc x t ⟨h'.le, ht.2⟩] at e3
        exact ⟨by linarith [mul_left_cancel₀ (hε x).ne' e3], Or.inl rfl⟩
      · rintro ⟨rfl, rfl | ⟨h0, -⟩⟩
        · rfl
        · linarith
  · rw [← hS]
    exact congrArg range (funext fun x => hinner x 0)
  · have he : k '' univ ×ˢ Ico 0 2 = interior W \ g '' {q : D × I | ε q.1 ≤ q.2} := by
      ext m
      constructor
      · rintro ⟨⟨x, s⟩, ⟨-, hs0, hs2⟩, rfl⟩
        rcases le_total s 1 with h | h
        · have e1 : k (x, s) = _ := hinner x ⟨s, hs0, h⟩
          rw [e1]
          refine ⟨hhW (mem_range_self _), ?_⟩
          rintro ⟨⟨y, t⟩, ht, e⟩
          have h0 := hgmem y t ⟨_, e.symm⟩
          have ht' : (ε y : ℝ) ≤ t := ht
          rw [h0] at ht'
          exact (hε y).not_ge ht'
        · rw [hk2 x s h]
          refine ⟨hgW x _ (hvle x s), ?_⟩
          rintro ⟨⟨y, t⟩, ht, e⟩
          obtain ⟨e1, e2⟩ : y = x ∧ t = v (x, s) := Prod.ext_iff.1 (hginj e)
          have ht' : (ε y : ℝ) ≤ t := ht
          have hs2' : s < 2 := hs2
          rw [e1, e2, hvc x s ⟨h, hs2'.le⟩] at ht'
          nlinarith [hε x]
      · rintro ⟨hm, hm'⟩
        rcases interior_subset hm with ⟨⟨x, s⟩, rfl⟩ | ⟨⟨x, s⟩, rfl⟩
        · have hs : s < ε x := not_le.1 fun hs => hm' ⟨(x, s), hs, rfl⟩
          refine ⟨(x, 1 + (s : ℝ) / ε x), ⟨mem_univ _, ?_, ?_⟩, houter x s hs.le⟩
          · have := div_nonneg s.2.1 (hε x).le
            linarith
          · have : (s : ℝ) / ε x < 1 := (div_lt_one (hε x)).2 hs
            linarith
        · exact ⟨(x, (s : ℝ)), ⟨mem_univ _, s.2.1, by linarith [s.2.2]⟩, hinner x s⟩
    rw [he]
    exact isOpen_interior.sdiff (hgcl _ (isClosed_le (by fun_prop) (by fun_prop)))

namespace Flow

variable (T : Flow S D)

/-- The tubular neighbourhood of a flow: the points reached up to the time `1`. -/
def nhd : Set M := T.k '' univ ×ˢ Icc 0 1

/-- The neighbourhood is closed. -/
theorem isClosed_nhd : IsClosed T.nhd :=
  T.isClosed_image _ (prod_mono subset_rfl (Icc_subset_Icc_right one_le_two))
    (isClosed_univ.prod isClosed_Icc)

/-- The flow starts on `S`. -/
theorem apply_zero_mem (x : D) : T.k (x, 0) ∈ S := T.range_zero.subset ⟨x, rfl⟩

/-- The flow is on `S` at the time `0` only. -/
theorem apply_mem_iff {x : D} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) : T.k (x, s) ∈ S ↔ s = 0 := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := T.range_zero.superset h
    exact ((T.eq_iff y x 0 ⟨le_rfl, zero_le_two⟩ s hs).1 hy).1.symm
  · rintro rfl
    exact T.apply_zero_mem x

/-- The flow is in the neighbourhood up to the time `1`. -/
theorem apply_mem_nhd_iff {x : D} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) :
    T.k (x, s) ∈ T.nhd ↔ s ≤ 1 := by
  constructor
  · rintro ⟨⟨y, t⟩, ⟨-, ht0, ht1⟩, h⟩
    exact ((T.eq_iff y x t ⟨ht0, by linarith⟩ s hs).1 h).1 ▸ ht1
  · exact fun h => ⟨_, ⟨mem_univ _, hs.1, h⟩, rfl⟩

open Classical in
/-- The map of the space that moves the points of the flow along the segments by the change of
time `r` and fixes the other points. -/
noncomputable def move (r : ℝ → ℝ) (m : M) : M :=
  if h : ∃ p ∈ (univ : Set D) ×ˢ Icc (0 : ℝ) 2, T.k p = m then
    T.k (h.choose.1, r h.choose.2) else m

/-- Two segments that meet still meet after a change of time. -/
theorem congr_time {r : ℝ → ℝ} {x y : D} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 2)
    (ht : t ∈ Icc (0 : ℝ) 2) (h0 : s = 0 → r 0 = 0) (h : T.k (y, t) = T.k (x, s)) :
    T.k (y, r t) = T.k (x, r s) := by
  obtain ⟨rfl, rfl | ⟨rfl, rfl⟩⟩ := (T.eq_iff _ _ _ ht _ hs).1 h
  · rfl
  · rw [h0 rfl]
    exact h

/-- A change of time along a segment. -/
theorem move_apply {r : ℝ → ℝ} {x : D} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) (h0 : s = 0 → r 0 = 0) :
    T.move r (T.k (x, s)) = T.k (x, r s) := by
  have h : ∃ p ∈ (univ : Set D) ×ˢ Icc (0 : ℝ) 2, T.k p = T.k (x, s) :=
    ⟨_, ⟨mem_univ _, hs⟩, rfl⟩
  rw [move, dif_pos h]
  exact T.congr_time hs h.choose_spec.1.2 h0 h.choose_spec.2

/-- A change of time fixes the points that lie on no segment before its end. -/
theorem move_of_notMem {r : ℝ → ℝ} (hr : r 2 = 2) {m : M} (hm : m ∉ T.k '' univ ×ˢ Ico 0 2) :
    T.move r m = m := by
  by_cases h : ∃ p ∈ (univ : Set D) ×ˢ Icc (0 : ℝ) 2, T.k p = m
  · obtain ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩ := h
    obtain rfl : s = 2 := le_antisymm hs.2 (not_lt.1 fun h => hm ⟨_, ⟨mem_univ _, hs.1, h⟩, rfl⟩)
    rw [T.move_apply hs fun h => absurd h two_ne_zero, hr]
  · exact dif_neg h

/-- A change of time is continuous, off `S` if it moves the starting points. -/
theorem continuousOn_move {r : ℝ → ℝ} (hc : Continuous r) (hr : r 2 = 2) {A : Set M}
    (hA : r 0 = 0 ∨ Disjoint A S) : ContinuousOn (T.move r) A := by
  rw [continuousOn_iff_isClosed]
  intro K hK
  refine ⟨T.k '' ((univ ×ˢ Icc 0 2) ∩ {p | T.k (p.1, r p.2) ∈ K}) ∪
    K ∩ (T.k '' univ ×ˢ Ico 0 2)ᶜ, ?_, ?_⟩
  · refine (T.isClosed_image _ inter_subset_left ?_).union (hK.inter T.isOpen_image.isClosed_compl)
    exact (isClosed_univ.prod isClosed_Icc).inter
      (hK.preimage (T.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd))))
  · have key : ∀ (x : D) (s : ℝ), s ∈ Icc (0 : ℝ) 2 → T.k (x, s) ∈ A →
        T.move r (T.k (x, s)) = T.k (x, r s) := fun x s hs hx => by
      refine T.move_apply hs fun h => hA.resolve_right fun hd => ?_
      exact disjoint_left.1 hd hx ((T.apply_mem_iff hs).2 h)
    ext m
    refine and_congr_left fun hmA => ?_
    by_cases hm : m ∈ T.k '' univ ×ˢ Ico 0 2
    · obtain ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩ := hm
      have hs' : s ∈ Icc (0 : ℝ) 2 := ⟨hs.1, hs.2.le⟩
      rw [mem_preimage, key x s hs' hmA]
      constructor
      · exact fun h => Or.inl ⟨(x, s), ⟨⟨mem_univ _, hs'⟩, h⟩, rfl⟩
      · rintro (⟨⟨y, t⟩, ⟨⟨-, ht⟩, h⟩, e⟩ | ⟨-, h⟩)
        · rw [← key x s hs' hmA, ← e, key y t ht (e ▸ hmA)]
          exact h
        · exact absurd ⟨_, ⟨mem_univ _, hs⟩, rfl⟩ h
    · rw [mem_preimage, T.move_of_notMem hr hm]
      constructor
      · exact fun h => Or.inr ⟨h, hm⟩
      · rintro (⟨⟨y, t⟩, ⟨⟨-, ht⟩, h⟩, e⟩ | ⟨h, -⟩)
        · rw [← T.move_of_notMem hr hm, ← e, key y t ht (e ▸ hmA)]
          exact h
        · exact h

/-- Between the times `0` and `2` the flow is an open embedding. -/
theorem isOpenEmbedding : IsOpenEmbedding fun p : D × Ioo (0 : ℝ) 2 => T.k (p.1, p.2) := by
  have hI : ∀ t : Ioo (0 : ℝ) 2, (t : ℝ) ∈ Icc (0 : ℝ) 2 := fun t => Ioo_subset_Icc_self t.2
  refine .of_continuous_injective_isOpenMap (T.continuous.comp (by fun_prop)) ?_ fun U hU => ?_
  · rintro ⟨x, s⟩ ⟨y, t⟩ h
    obtain ⟨h1, rfl | ⟨h2, -⟩⟩ := (T.eq_iff _ _ _ (hI s) _ (hI t)).1 h
    · exact Prod.ext rfl (Subtype.ext h1)
    · exact absurd h2 s.2.1.ne'
  · set U' : Set (D × ℝ) := Prod.map id Subtype.val '' U
    have hU' : IsOpen U' := (IsOpenMap.id.prodMap isOpen_Ioo.isOpenMap_subtype_val) _ hU
    have hK : IsClosed (T.k '' (univ ×ˢ Icc 0 2 ∩ U'ᶜ)) := T.isClosed_image _ inter_subset_left
      ((isClosed_univ.prod isClosed_Icc).inter hU'.isClosed_compl)
    convert T.isOpen_image.inter hK.isOpen_compl using 1
    ext m
    constructor
    · rintro ⟨⟨x, s⟩, hs, rfl⟩
      refine ⟨⟨_, ⟨mem_univ _, s.2.1.le, s.2.2⟩, rfl⟩, ?_⟩
      rintro ⟨⟨y, t⟩, ⟨⟨-, ht⟩, hn⟩, h⟩
      obtain ⟨rfl, rfl | ⟨h2, -⟩⟩ := (T.eq_iff _ _ _ ht _ (hI s)).1 h
      · exact hn ⟨_, hs, rfl⟩
      · exact s.2.1.ne' h2
    · rintro ⟨⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩, hm⟩
      obtain ⟨⟨y, t⟩, ht, h⟩ : (x, s) ∈ U' := by
        by_contra hn
        exact hm ⟨_, ⟨⟨mem_univ _, hs.1, hs.2.le⟩, hn⟩, rfl⟩
      exact ⟨_, ht, congrArg T.k h⟩

include T in
/-- If `D` is a surface, it is properly embedded. -/
theorem isProperSubmanifold
    (hD : ∀ y : D, ∃ ψ : OpenPartialHomeomorph D (EuclideanHalfSpace 2), y ∈ ψ.source) :
    TopManifold.IsProperSubmanifold 3 2 D := by
  have hI : Nonempty (Ioo (0 : ℝ) 2) := ⟨⟨1, zero_lt_one, one_lt_two⟩⟩
  have h := TopManifold.isProperSubmanifold_prod_singleton_of_halfSpace (k := 2) (m := 1)
    (X := Ioo (0 : ℝ) 2) (p := ⟨1, zero_lt_one, one_lt_two⟩) hD
    ⟨(isOpen_Ioo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans
      TopManifold.realEuclidean.toOpenPartialHomeomorph, by simp⟩
  have hpre : (fun p : D × Ioo (0 : ℝ) 2 => T.k (p.1, p.2)) ⁻¹' D =
      univ ×ˢ {⟨1, zero_lt_one, one_lt_two⟩} := by
    ext ⟨x, s⟩
    constructor
    · intro hx
      have h1 := T.apply_one ⟨_, hx⟩
      refine ⟨mem_univ _, Subtype.ext ?_⟩
      exact ((T.eq_iff _ _ _ ⟨zero_le_one, one_le_two⟩ _ (Ioo_subset_Icc_self s.2)).1 h1).1.symm
    · rintro ⟨-, rfl⟩
      show T.k (x, 1) ∈ D
      rw [T.apply_one]
      exact x.2
  have hcl : IsClosed D := by
    have h1 : D = T.k '' univ ×ˢ {1} := by
      ext m
      constructor
      · exact fun hm => ⟨(⟨m, hm⟩, 1), ⟨mem_univ _, rfl⟩, T.apply_one _⟩
      · rintro ⟨⟨x, s⟩, ⟨-, rfl⟩, rfl⟩
        rw [T.apply_one]
        exact x.2
    rw [h1]
    refine T.isClosed_image _ (prod_mono subset_rfl ?_) (isClosed_univ.prod isClosed_singleton)
    exact singleton_subset_iff.2 ⟨zero_le_one, one_le_two⟩
  refine ⟨by norm_num, hcl, fun x hx => ?_⟩
  have h2 := h.2.2 (⟨x, hx⟩, ⟨1, zero_lt_one, one_lt_two⟩) ⟨mem_univ _, rfl⟩
  rw [← hpre] at h2
  have h3 := h2.imp (TopManifold.HasFlatChartAt.of_isOpenEmbedding T.isOpenEmbedding)
    (TopManifold.HasBoundaryChartAt.of_isOpenEmbedding T.isOpenEmbedding)
  simp only [T.apply_one] at h3
  exact h3

end Flow

end Manifold3.TubularBoundary

open scoped Manifold in
/-- A topological manifold is metrizable. -/
theorem TopManifold.IsTopologicalManifold.metrizableSpace {n : ℕ} [NeZero n] {M : Type*}
    [TopologicalSpace M] (hM : IsTopologicalManifold n M) : TopologicalSpace.MetrizableSpace M := by
  obtain ⟨_, _, ⟨_⟩⟩ := isTopologicalManifold_iff_nonempty_chartedSpace.1 hM
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ n)
  infer_instance

/-- The boundary of a tubular neighbourhood of a properly embedded surface of a 3-manifold is a
properly embedded surface. -/
theorem Manifold3.IsTubularBoundary.isProperSubmanifold {M : Type*} [TopologicalSpace M]
    {S D : Set M} (hM : TopManifold.IsTopologicalManifold 3 M)
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (h : IsTubularBoundary S D) :
    TopManifold.IsProperSubmanifold 3 2 D := by
  have := hM.metrizableSpace
  obtain ⟨T⟩ := TubularBoundary.nonempty_flow h
  refine T.isProperSubmanifold fun y => ?_
  obtain ⟨τ, h, hτ, hfix, hh, hcl, -, hinj, hf, -⟩ := h
  obtain ⟨e, hy, -⟩ := TubularBoundary.isLocalHomeomorph_proj hτ hfix hh hcl hinj hf y
  obtain ⟨ψ, hψ⟩ := (hS.isTopologicalManifold hM).exists_halfSpace_chart (e y)
  exact ⟨e.trans ψ, by simp [hy, hψ]⟩
