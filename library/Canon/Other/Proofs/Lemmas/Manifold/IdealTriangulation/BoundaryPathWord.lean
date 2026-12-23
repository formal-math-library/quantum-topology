import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryTails
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.CuspFan

/-!
# The word of a path in the boundary

A path in the boundary through marked points, lifted to the word covering off them with one cusp
on both sides of each, passes every marked point from the end of one boundary side to the start of
the next, always in the same direction. So its lift changes by the word of a route round the
marked points, and an arc with the same lift at the ends has a colouring with a chain.

## Main definitions

* `Canon.IdealTriangulation.IsBoundaryPathLift`: such a path with its lift.

## Main results

* `Canon.IdealTriangulation.IsBoundaryPathLift.hasBoundaryChain`: the chain.
-/

noncomputable section

open Set Filter Relation
open scoped Topology

namespace Canon.IdealTriangulation

open TriangleGluing

variable {S : MarkedSurface} (T : IdealTriangulation S)
  [TopologicalSpace (FreeGroup (Fin T.numEdges))] [DiscreteTopology (FreeGroup (Fin T.numEdges))]

/-- A simple path in the boundary with unmarked ends and a lift of its unmarked part, which has one
cusp on both sides of each marked point of the path. -/
structure IsBoundaryPathLift (g : ℝ → S.carrier) (G : ℝ → T.CrossingSpace T.freeSheets) :
    Prop where
  continuousOn : ContinuousOn g (Icc (-1) 1)
  injOn : InjOn g (Icc (-1) 1)
  mapsTo : MapsTo g (Icc (-1) 1) S.boundary
  left_notMem : g (-1) ∉ S.marked
  right_notMem : g 1 ∉ S.marked
  lift_continuousOn : ContinuousOn G (Icc (-1) 1 ∩ g ⁻¹' (S.marked : Set S.carrier)ᶜ)
  proj_eq : ∀ x ∈ Icc (-1 : ℝ) 1, g x ∉ S.marked → (T.crossingProj T.freeSheets (G x)).1 = g x
  cusp : ∀ p ∈ Icc (-1 : ℝ) 1, g p ∈ S.marked →
    ∃ c, ∀ᶠ x in 𝓝[≠] p, T.HasCusp T.freeSheets (G x) c

variable {T}

namespace IsBoundaryPathLift

variable {g : ℝ → S.carrier} {G : ℝ → T.CrossingSpace T.freeSheets}

/-- The marked parameters are finite. -/
lemma finite_marks (hB : T.IsBoundaryPathLift g G) :
    {x | x ∈ Icc (-1 : ℝ) 1 ∧ g x ∈ S.marked}.Finite :=
  Finite.of_finite_image (S.marked.finite_toSet.subset (image_subset_iff.2 fun _ hx => hx.2))
    (hB.injOn.mono fun _ hx => hx.1)

/-- A marked parameter is not an end. -/
lemma mem_Ioo_of_marked (hB : T.IsBoundaryPathLift g G) {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1)
    (hm : g p ∈ S.marked) : p ∈ Ioo (-1 : ℝ) 1 := by
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hp with rfl | rfl | h
  exacts [absurd hm hB.left_notMem, absurd hm hB.right_notMem, h]

/-- Along an unmarked interval the path stays in one boundary side and on one sheet there. -/
lemma exists_side (hB : T.IsBoundaryPathLift g G) {J : Set ℝ} (hJ : IsPreconnected J)
    (hne : J.Nonempty) (hsub : J ⊆ Icc (-1) 1) (hm : ∀ x ∈ J, g x ∉ S.marked) :
    ∃ h : Fin T.numFaces × Fin 3, (T.edge (T.side h.1 h.2)).IsBoundary ∧
      MapsTo g J (T.edge (T.side h.1 h.2)).inner ∧
      ∀ x ∈ J, ∀ y ∈ J, T.sheet T.freeSheets (.inr (T.side h.1 h.2)) (G x) =
        T.sheet T.freeSheets (.inr (T.side h.1 h.2)) (G y) := by
  obtain ⟨h, hb, hh⟩ := T.exists_boundarySide (hne.image g)
    (hJ.image g (hB.continuousOn.mono hsub)) (hB.mapsTo.mono_left hsub).image_subset
    (forall_mem_image.2 hm)
  refine ⟨h, hb, fun x hx => hh (mem_image_of_mem g hx), fun x hx y hy => ?_⟩
  refine T.sheet_eq_of_isPreconnected (c := .inr (T.side h.1 h.2)) _ hJ
    (hB.lift_continuousOn.mono fun z hz => ⟨hsub hz, hm z hz⟩) (fun z hz => ?_) hx hy
  show (T.crossingProj _ (G z)).1 ∈ T.edgeStar _
  rw [hB.proj_eq z (hsub hz) (hm z hz)]
  exact .inl (hh (mem_image_of_mem g hz))

/-- **Passing a marked point**: the two tails there are at the far end of one side and the near end
of the other, joined by a fan, or the other way round. -/
theorem exists_tails (hB : T.IsBoundaryPathLift g G) {p : ℝ}
    (hp : p ∈ Icc (-1 : ℝ) 1) (hm : g p ∈ S.marked) :
    ∃ (h h' : Fin T.numFaces × Fin 3) (n n' : Fin 3) (ε : ℝ), 0 < ε ∧ -1 ≤ p - ε ∧ p + ε ≤ 1 ∧
      (∀ x ∈ Ioo (p - ε) (p + ε), x ≠ p → g x ∉ S.marked) ∧
      (T.edge (T.side h.1 h.2)).IsBoundary ∧ (T.edge (T.side h'.1 h'.2)).IsBoundary ∧
      MapsTo g (Ioo (p - ε) p) (T.edge (T.side h.1 h.2)).inner ∧
      MapsTo g (Ioo p (p + ε)) (T.edge (T.side h'.1 h'.2)).inner ∧
      T.IsTail g (𝓝[<] p) h n ∧ T.IsTail g (𝓝[>] p) h' n' ∧
      (n = h.2 + 1 ∧ n' = h'.2 ∧ (∀ x ∈ Ioo (p - ε) p, ∀ y ∈ Ioo p (p + ε),
          ReflTransGen T.FanStep
            (prevSide h', T.sheet T.freeSheets (.inr (T.side h'.1 h'.2)) (G y))
            (h, T.sheet T.freeSheets (.inr (T.side h.1 h.2)) (G x))) ∨
        n = h.2 ∧ n' = h'.2 + 1) := by
  obtain ⟨hp₁, hp₂⟩ := hB.mem_Ioo_of_marked hp hm
  have hev : ∀ᶠ x in 𝓝 p, x ∈ Icc (-1 : ℝ) 1 ∧ (x ≠ p → g x ∉ S.marked) := by
    filter_upwards [Icc_mem_nhds hp₁ hp₂,
      (hB.finite_marks.sdiff (t := {p})).isClosed.isOpen_compl.mem_nhds
        (show p ∈ _ from fun h => h.2 rfl)] with x hx hx'
    exact ⟨hx, fun hne hxm => hx' ⟨⟨hx, hxm⟩, hne⟩⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hI : ∀ x ∈ Ioo (p - ε) (p + ε), x ∈ Icc (-1 : ℝ) 1 ∧ (x ≠ p → g x ∉ S.marked) :=
    fun x hx => hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  have hlo : -1 ≤ p - ε / 2 := (hI _ ⟨by linarith, by linarith⟩).1.1
  have hhi : p + ε / 2 ≤ 1 := (hI _ ⟨by linarith, by linarith⟩).1.2
  set δ := ε / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hI' : ∀ x ∈ Ioo (p - δ) (p + δ), x ∈ Icc (-1 : ℝ) 1 ∧ (x ≠ p → g x ∉ S.marked) :=
    fun x hx => hI x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hL : ∀ x ∈ Ioo (p - δ) p, x ∈ Icc (-1 : ℝ) 1 ∧ g x ∉ S.marked := fun x hx =>
    ⟨(hI' x ⟨hx.1, by linarith [hx.2]⟩).1, (hI' x ⟨hx.1, by linarith [hx.2]⟩).2 hx.2.ne⟩
  have hR : ∀ x ∈ Ioo p (p + δ), x ∈ Icc (-1 : ℝ) 1 ∧ g x ∉ S.marked := fun x hx =>
    ⟨(hI' x ⟨by linarith [hx.1], hx.2⟩).1, (hI' x ⟨by linarith [hx.1], hx.2⟩).2 hx.1.ne'⟩
  obtain ⟨h, hb, hh, hconst⟩ := hB.exists_side isPreconnected_Ioo
    (nonempty_Ioo.2 (by linarith)) (fun x hx => (hL x hx).1) fun x hx => (hL x hx).2
  obtain ⟨h', hb', hh', hconst'⟩ := hB.exists_side isPreconnected_Ioo
    (nonempty_Ioo.2 (by linarith)) (fun x hx => (hR x hx).1) fun x hx => (hR x hx).2
  have hlim : ∀ {l : Filter ℝ}, l ≤ 𝓝 p → Tendsto g l (𝓝 (g p)) := fun hl =>
    ((hB.continuousOn.continuousAt (Icc_mem_nhds hp₁ hp₂)).tendsto.mono_left hl)
  obtain ⟨n, hn, ht⟩ := exists_isTail (l := 𝓝[<] p) (I := Ioo (p - δ) p)
    (fun U hU => by
      obtain ⟨a, ha, haU⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hU
      exact ⟨_, Ioo_mem_nhdsLT ha, haU, isPreconnected_Ioo⟩)
    (Ioo_mem_nhdsLT (by linarith)) (hB.continuousOn.mono fun x hx => (hL x hx).1) hh hm
    (hlim nhdsWithin_le_nhds)
  obtain ⟨n', hn', ht'⟩ := exists_isTail (l := 𝓝[>] p) (I := Ioo p (p + δ))
    (fun U hU => by
      obtain ⟨a, ha, haU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
      exact ⟨_, Ioo_mem_nhdsGT ha, haU, isPreconnected_Ioo⟩)
    (Ioo_mem_nhdsGT (by linarith)) (hB.continuousOn.mono fun x hx => (hR x hx).1) hh' hm
    (hlim nhdsWithin_le_nhds)
  -- different ends
  have hne : ¬(h = h' ∧ n = n') := by
    rintro ⟨rfl, rfl⟩
    obtain ⟨x, hx, y, hy, e⟩ := ht.exists_eq ht' (I := Ioo (p - δ) p) (I' := Ioo p (p + δ))
      (Ioo_mem_nhdsLT (by linarith)) (Ioo_mem_nhdsGT (by linarith)) isPreconnected_Ioo
      (hB.continuousOn.mono fun x hx => (hR x hx).1) hh'
    linarith [hx.2, hy.1, hB.injOn (hL x hx).1 (hR y hy).1 e]
  -- one cusp
  obtain ⟨c, hc⟩ := hB.cusp p hp hm
  have hcusp : ∀ x ∈ Ioo (p - δ) p, ∀ y ∈ Ioo p (p + δ),
      T.cuspMk T.freeSheets h.1 n (T.sheet T.freeSheets (.inr (T.side h.1 h.2)) (G x)) =
        T.cuspMk T.freeSheets h'.1 n' (T.sheet T.freeSheets (.inr (T.side h'.1 h'.2)) (G y)) := by
    have hw : ∀ {k : Fin T.numFaces × Fin 3}, (T.edge (T.side k.1 k.2)).IsBoundary →
        ∀ a, T.freeSheets k.1 k.2 a = a := fun hk a => by
      simp [freeSheets, T.sideWeight_of_isBoundary hk]
    intro x hx y hy
    have h₁ : ∀ᶠ z in 𝓝[<] p, T.HasCusp T.freeSheets (G z) (T.cuspMk T.freeSheets h.1 n
        (T.sheet T.freeSheets (.inr (T.side h.1 h.2)) (G x))) := ht.eventually_hasCusp (by
      filter_upwards [Ioo_mem_nhdsLT (show p - δ < p by linarith)] with z hz
      exact ⟨hB.proj_eq z (hL z hz).1 (hL z hz).2, (hconst z hz x hx).trans (hw hb _).symm⟩)
    have h₂ : ∀ᶠ z in 𝓝[>] p, T.HasCusp T.freeSheets (G z) (T.cuspMk T.freeSheets h'.1 n'
        (T.sheet T.freeSheets (.inr (T.side h'.1 h'.2)) (G y))) := ht'.eventually_hasCusp (by
      filter_upwards [Ioo_mem_nhdsGT (show p < p + δ by linarith)] with z hz
      exact ⟨hB.proj_eq z (hR z hz).1 (hR z hz).2, (hconst' z hz y hy).trans (hw hb' _).symm⟩)
    obtain ⟨z, hz, hzc⟩ := (h₁.and (hc.filter_mono
      (nhdsWithin_mono p fun z (hz : z < p) => hz.ne))).exists
    obtain ⟨u, hu, huc⟩ := (h₂.and (hc.filter_mono
      (nhdsWithin_mono p fun z (hz : p < z) => hz.ne'))).exists
    exact (cusp_unique hz hzc).trans (cusp_unique huc hu)
  have hbs : ∀ {k : Fin T.numFaces × Fin 3}, (T.edge (T.side k.1 k.2)).IsBoundary →
      T.gluing.IsBoundarySide k ∧ T.gluing.IsBoundarySide (nextSide (prevSide k)) := fun hk => by
    rw [nextSide_prevSide]
    exact ⟨(T.gluing_isBoundaryEdge_iff _).2 hk, (T.gluing_isBoundaryEdge_iff _).2 hk⟩
  have hpk : ∀ k : Fin 3, k + 2 + 1 = k := by decide
  obtain ⟨x₀, hx₀⟩ : (Ioo (p - δ) p).Nonempty := nonempty_Ioo.2 (by linarith)
  obtain ⟨y₀, hy₀⟩ : (Ioo p (p + δ)).Nonempty := nonempty_Ioo.2 (by linarith)
  refine ⟨h, h', n, n', δ, hδ, hlo, hhi, fun x hx => (hI' x hx).2, hb, hb', hh, hh', ht, ht', ?_⟩
  rcases hn with rfl | rfl <;> rcases hn' with rfl | rfl
  · have e := T.eq_of_first (hbs hb).2 (hbs hb').2
      (by simpa [prevSide, hpk] using hcusp x₀ hx₀ y₀ hy₀)
    obtain rfl : h = h' := by simpa using congrArg nextSide e
    exact absurd ⟨rfl, rfl⟩ hne
  · exact .inr ⟨rfl, rfl⟩
  · refine .inl ⟨rfl, rfl, fun x hx y hy => T.reflTransGen_fanStep (hbs hb').2 ?_⟩
    simpa [prevSide, hpk] using (hcusp x hx y hy).symm
  · obtain rfl := T.eq_of_last (hbs hb).1 (hbs hb').1 (hcusp x₀ hx₀ y₀ hy₀)
    exact absurd ⟨rfl, rfl⟩ hne

/-- The marked parameter before a point, if there is one. -/
lemma exists_prev (hB : T.IsBoundaryPathLift g G) {x : ℝ}
    (hne : {z | (z ∈ Icc (-1 : ℝ) 1 ∧ g z ∈ S.marked) ∧ z < x}.Nonempty) :
    ∃ p, (p ∈ Icc (-1 : ℝ) 1 ∧ g p ∈ S.marked) ∧ p < x ∧
      ∀ z ∈ Ioo p x, z ∈ Icc (-1 : ℝ) 1 → g z ∉ S.marked := by
  obtain ⟨p, hp, hmax⟩ := Set.exists_max_image _ id (hB.finite_marks.subset fun _ hz => hz.1) hne
  exact ⟨p, hp.1, hp.2, fun z hz hzI hzm =>
    absurd (hmax z ⟨⟨hzI, hzm⟩, hz.2⟩) (not_le.2 hz.1)⟩

/-- The marked point is passed from the end of a side. -/
def Good (g : ℝ → S.carrier) (T : IdealTriangulation S) (p : ℝ) : Prop :=
  ∃ h : Fin T.numFaces × Fin 3, (T.edge (T.side h.1 h.2)).IsBoundary ∧
    T.IsTail g (𝓝[<] p) h (h.2 + 1)

/-- **All marked points are passed in one direction.** -/
theorem good_iff (hB : T.IsBoundaryPathLift g G) {p q : ℝ}
    (hp : p ∈ Icc (-1 : ℝ) 1) (hpm : g p ∈ S.marked) (hq : q ∈ Icc (-1 : ℝ) 1)
    (hqm : g q ∈ S.marked) : Good g T p ↔ Good g T q := by
  suffices key : ∀ n p q, p ∈ Icc (-1 : ℝ) 1 → g p ∈ S.marked → q ∈ Icc (-1 : ℝ) 1 →
      g q ∈ S.marked → p < q → {z | (z ∈ Icc (-1 : ℝ) 1 ∧ g z ∈ S.marked) ∧ z < q}.ncard = n →
      (Good g T p ↔ Good g T q) by
    rcases lt_trichotomy p q with h | rfl | h
    exacts [key _ p q hp hpm hq hqm h rfl, Iff.rfl, (key _ q p hq hqm hp hpm h rfl).symm]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p q hp hpm hq hqm hpq hn
    obtain ⟨r, ⟨hr, hrm⟩, hrq, hfree⟩ := hB.exists_prev ⟨p, ⟨hp, hpm⟩, hpq⟩
    have hstep : Good g T r ↔ Good g T q := by
      obtain ⟨h₁, h, n₁, m, ε, hε, -, hεr, -, hb₁, hb, -, hh, ht₁, ht, hor⟩ :=
        hB.exists_tails hr hrm
      obtain ⟨h', h₂, m', n₂, ε', hε', hεq, -, -, hb', -, hh', -, ht', -, hor'⟩ :=
        hB.exists_tails hq hqm
      have hJ : ∀ x ∈ Ioo r q, x ∈ Icc (-1 : ℝ) 1 ∧ g x ∉ S.marked := fun x hx =>
        have hxI : x ∈ Icc (-1 : ℝ) 1 := ⟨hr.1.trans hx.1.le, hx.2.le.trans hq.2⟩
        ⟨hxI, hfree x hx hxI⟩
      obtain ⟨k, hkb, hk, -⟩ := hB.exists_side isPreconnected_Ioo (nonempty_Ioo.2 hrq)
        (fun x hx => (hJ x hx).1) fun x hx => (hJ x hx).2
      obtain ⟨x, hx₁, hx₂⟩ : ∃ x, x ∈ Ioo r (r + ε) ∧ x < q := by
        obtain ⟨x, hx⟩ := exists_between (lt_min (lt_add_of_pos_right r hε) hrq)
        exact ⟨x, ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩, hx.2.trans_le (min_le_right _ _)⟩
      obtain rfl := T.eq_of_isBoundarySide hkb (hk ⟨hx₁.1, hx₂⟩) (hh hx₁)
      obtain ⟨y, hy₁, hy₂⟩ : ∃ y, y ∈ Ioo (q - ε') q ∧ r < y := by
        obtain ⟨y, hy⟩ := exists_between (max_lt (sub_lt_self q hε') hrq)
        exact ⟨y, ⟨(le_max_left _ _).trans_lt hy.1, hy.2⟩, (le_max_right _ _).trans_lt hy.1⟩
      obtain rfl := T.eq_of_isBoundarySide hkb (hk ⟨hy₂, hy₁.2⟩) (hh' hy₁)
      -- the two ends of the side between them
      have hne : m ≠ m' := by
        rintro rfl
        obtain ⟨z, hz, u, hu, e⟩ := ht.exists_eq ht' (I := Ioo r ((r + q) / 2))
          (I' := Ioo ((r + q) / 2) q) (Ioo_mem_nhdsGT (by linarith)) (Ioo_mem_nhdsLT (by linarith))
          isPreconnected_Ioo
          (hB.continuousOn.mono fun w hw => (hJ w ⟨by linarith [hw.1], hw.2⟩).1)
          fun w hw => hk ⟨by linarith [hw.1], hw.2⟩
        linarith [hz.2, hu.1, hB.injOn (hJ z ⟨hz.1, by linarith [hz.2]⟩).1
          (hJ u ⟨by linarith [hu.1], hu.2⟩).1 e]
      have h3 : ∀ k : Fin 3, k + 1 ≠ k := by decide
      constructor
      · rintro ⟨k₁, hk₁, htk⟩
        obtain ⟨rfl, e⟩ := ht₁.unique htk hb₁
        rcases hor with ⟨-, rfl, -⟩ | ⟨e', -⟩
        · rcases ht'.eq_or_eq with rfl | rfl
          exacts [absurd rfl hne, ⟨_, hkb, ht'⟩]
        · exact absurd (e.trans e') (h3 _)
      · rintro ⟨k₁, hk₁, htk⟩
        obtain ⟨rfl, e⟩ := ht'.unique htk hb'
        rcases hor with ⟨rfl, -, -⟩ | ⟨-, rfl⟩
        · exact ⟨h₁, hb₁, ht₁⟩
        · exact absurd e hne
    by_cases hpr : p = r
    · rwa [hpr]
    have hlt : p < r := lt_of_le_of_ne (not_lt.1 fun h => hfree p ⟨h, hpq⟩ hp hpm) hpr
    refine (ih _ ?_ p r hp hpm hr hrm hlt rfl).trans hstep
    rw [← hn]
    exact ncard_lt_ncard ⟨fun z hz => ⟨hz.1, hz.2.trans hrq⟩,
      fun hss => lt_irrefl r (hss ⟨⟨hr, hrm⟩, hrq⟩).2⟩
      (hB.finite_marks.subset fun _ hz => hz.1)

/-- **The route along the boundary**: when all marked points are passed in the direction of the
path, the lift at the first end is that at any point times the word of the route from there. -/
theorem exists_route (hB : T.IsBoundaryPathLift g G) (hG : T.gluing.HasNoEar)
    (hgood : ∀ p ∈ Icc (-1 : ℝ) 1, g p ∈ S.marked → Good g T p) {l : Fin T.numFaces × Fin 3}
    (hl : (T.edge (T.side l.1 l.2)).IsBoundary) (hlm : g (-1) ∈ (T.edge (T.side l.1 l.2)).inner)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hxm : g x ∉ S.marked) {h : Fin T.numFaces × Fin 3}
    (hb : (T.edge (T.side h.1 h.2)).IsBoundary) (hh : g x ∈ (T.edge (T.side h.1 h.2)).inner) :
    ∃ H, T.Route h H l ∧ T.sheet T.freeSheets (.inr (T.side l.1 l.2)) (G (-1)) =
      T.sidesWord H * T.sheet T.freeSheets (.inr (T.side h.1 h.2)) (G x) := by
  obtain ⟨n, hn⟩ : ∃ n, {z | (z ∈ Icc (-1 : ℝ) 1 ∧ g z ∈ S.marked) ∧ z < x}.ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing x h with
  | _ n ih =>
    by_cases hne : {z | (z ∈ Icc (-1 : ℝ) 1 ∧ g z ∈ S.marked) ∧ z < x}.Nonempty
    swap
    · -- no marked point before
      have hfree : ∀ z ∈ Icc (-1) x, g z ∉ S.marked := fun z hz hzm => by
        rcases hz.2.eq_or_lt with e | e
        exacts [hxm (e ▸ hzm), hne ⟨z, ⟨⟨hz.1, hz.2.trans hx.2⟩, hzm⟩, e⟩]
      obtain ⟨k, hkb, hk, hconst⟩ := hB.exists_side isPreconnected_Icc (nonempty_Icc.2 hx.1)
        (Icc_subset_Icc_right hx.2) hfree
      obtain rfl := T.eq_of_isBoundarySide hkb (hk (right_mem_Icc.2 hx.1)) hh
      obtain rfl := T.eq_of_isBoundarySide hkb (hk (left_mem_Icc.2 hx.1)) hlm
      refine ⟨[], .last ((T.gluing_isBoundaryEdge_iff _).2 hl), ?_⟩
      rw [hconst _ (left_mem_Icc.2 hx.1) _ (right_mem_Icc.2 hx.1), sidesWord, List.reverse_nil,
        List.map_nil, ← FreeGroup.one_eq_mk, one_mul]
    obtain ⟨p, ⟨hp, hpm⟩, hpx, hfree⟩ := hB.exists_prev hne
    obtain ⟨h₁, h', n₁, m, ε, hε, hεl, hεr, hεf, hb₁, hb', hh₁, hh', ht₁, -, hor⟩ :=
      hB.exists_tails hp hpm
    obtain ⟨k₁, hk₁, htk⟩ := hgood p hp hpm
    obtain ⟨rfl, e⟩ := ht₁.unique htk hb₁
    obtain ⟨-, -, hfan⟩ := hor.resolve_right
      fun h => (show ∀ k : Fin 3, k + 1 ≠ k by decide) _ (e.trans h.1)
    have hne' : prevSide h' ≠ k₁ := fun e => hG k₁ ((T.gluing_isBoundaryEdge_iff _).2 hb₁)
      (by rw [← e, nextSide_prevSide]; exact (T.gluing_isBoundaryEdge_iff _).2 hb')
    -- the side before the point
    obtain ⟨y, hy⟩ : (Ioo (p - ε) p).Nonempty := nonempty_Ioo.2 (by linarith)
    have hyI : y ∈ Icc (-1 : ℝ) 1 := ⟨hεl.trans hy.1.le, hy.2.le.trans hp.2⟩
    obtain ⟨H, hH, he⟩ := ih _ (by
        rw [← hn]
        exact ncard_lt_ncard ⟨fun z hz => ⟨hz.1, hz.2.trans (hy.2.trans hpx)⟩,
          fun hss => lt_asymm hy.2 (hss ⟨⟨hp, hpm⟩, hpx⟩).2⟩
          (hB.finite_marks.subset fun _ hz => hz.1))
      hyI (hεf y ⟨hy.1, by linarith [hy.2]⟩ hy.2.ne) hb₁ (hh₁ hy) rfl
    -- the side after it
    have hJ : ∀ z ∈ Ioc p x, z ∈ Icc (-1 : ℝ) 1 ∧ g z ∉ S.marked := fun z hz => by
      have hzI : z ∈ Icc (-1 : ℝ) 1 := ⟨hp.1.trans hz.1.le, hz.2.trans hx.2⟩
      refine ⟨hzI, ?_⟩
      rcases hz.2.eq_or_lt with e | e
      exacts [e ▸ hxm, hfree z ⟨hz.1, e⟩ hzI]
    obtain ⟨k, hkb, hk, hconst⟩ := hB.exists_side isPreconnected_Ioc (nonempty_Ioc.2 hpx)
      (fun z hz => (hJ z hz).1) fun z hz => (hJ z hz).2
    obtain ⟨z, hz⟩ := exists_between (lt_min (lt_add_of_pos_right p hε) hpx)
    have hz₁ : z ∈ Ioo p (p + ε) := ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩
    have hz₂ : z ∈ Ioc p x := ⟨hz.1, (hz.2.trans_le (min_le_right _ _)).le⟩
    obtain rfl := T.eq_of_isBoundarySide hkb (hk ⟨hpx, le_rfl⟩) hh
    obtain rfl := T.eq_of_isBoundarySide hkb (hk hz₂) (hh' hz₁)
    obtain ⟨H', hH', he'⟩ := hH.exists_of_pass ((T.gluing_isBoundaryEdge_iff _).2 hb) hne'
      (hfan y hy z hz₁)
    exact ⟨H', hH', by rw [he, ← he', hconst z hz₂ x ⟨hpx, le_rfl⟩]⟩

/-- An arc whose lift has the ends of that of the path gives a chain, when the marked points are
passed in the direction of the path and the arc starts at its last point. -/
lemma hasBoundaryChain_of_good (hB : T.IsBoundaryPathLift g G) (hG : T.gluing.HasNoEar)
    (hgood : ∀ p ∈ Icc (-1 : ℝ) 1, g p ∈ S.marked → Good g T p) {γ : ℝ → S.carrier}
    {c : Fin T.numFaces × Fin 3 → ℕ} {s t : Fin T.numFaces × Fin 3}
    {H : List (Fin T.numFaces × Fin 3)} (hc : T.CrossesAlong γ c 0 s H 1 t)
    {Γ : ℝ → T.CrossingSpace T.freeSheets} (hΓ : ContinuousOn Γ (Icc 0 1))
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, (T.crossingProj T.freeSheets (Γ u)).1 = γ u)
    (h₀ : Γ 0 = G 1) (h₁ : Γ 1 = G (-1)) : T.gluing.HasBoundaryChain c := by
  have e₀ : γ 0 = g 1 := by
    rw [← hp 0 (left_mem_Icc.2 zero_le_one), h₀, hB.proj_eq 1 (by norm_num) hB.right_notMem]
  have e₁ : γ 1 = g (-1) := by
    rw [← hp 1 (right_mem_Icc.2 zero_le_one), h₁, hB.proj_eq (-1) (by norm_num) hB.left_notMem]
  obtain ⟨hs, ht⟩ := hc.ends_mem
  rw [e₀] at hs
  rw [e₁] at ht
  have hbd : ∀ {k : Fin T.numFaces × Fin 3} {x : ℝ}, x ∈ Icc (-1 : ℝ) 1 →
      g x ∈ (T.edge (T.side k.1 k.2)).inner → (T.edge (T.side k.1 k.2)).IsBoundary :=
    fun hx hk => (T.edge _).isInterior_or_isBoundary.resolve_left fun hi =>
      disjoint_left.1 (modelWithCornersEuclideanHalfSpace 2).disjoint_interior_boundary (hi hk)
        (hB.mapsTo hx)
  have hbs := hbd (by norm_num) hs
  have hbt := hbd (by norm_num) ht
  obtain ⟨H₁, hR, he⟩ := hB.exists_route hG hgood hbt ht (by norm_num) hB.right_notMem hbs hs
  have hsheet := CrossesAlong.sheet_eq T hc hΓ hp
  rw [h₀, h₁, T.sideWeight_of_isBoundary hbs, T.sideWeight_of_isBoundary hbt, inv_one, one_mul,
    one_mul] at hsheet
  exact hc.crossesTo.hasBoundaryChain ((T.gluing_isBoundaryEdge_iff _).2 hbs) hR
    (mul_right_cancel (hsheet.symm.trans he))

/-- The path run backwards. -/
lemma comp_neg (hB : T.IsBoundaryPathLift g G) :
    T.IsBoundaryPathLift (fun x => g (-x)) fun x => G (-x) := by
  have hm : MapsTo (Neg.neg : ℝ → ℝ) (Icc (-1) 1) (Icc (-1) 1) :=
    fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  refine ⟨hB.continuousOn.comp continuous_neg.continuousOn hm,
    fun x hx y hy e => neg_injective (hB.injOn (hm hx) (hm hy) e), fun x hx => hB.mapsTo (hm hx),
    by simpa using hB.right_notMem, hB.left_notMem,
    hB.lift_continuousOn.comp continuous_neg.continuousOn fun x hx => ⟨hm hx.1, hx.2⟩,
    fun x hx => hB.proj_eq _ (hm hx), fun p hp hpm => ?_⟩
  obtain ⟨c, hc⟩ := hB.cusp _ (hm hp) hpm
  exact ⟨c, (tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto p).mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono fun x (hx : x ≠ p) => show -x ≠ -p from
      fun e => hx (neg_injective e)⟩).eventually hc⟩

/-- **An arc whose lift has the ends of that of a path in the boundary gives a chain.** -/
theorem hasBoundaryChain (hB : T.IsBoundaryPathLift g G) (hG : T.gluing.HasNoEar)
    {γ : ℝ → S.carrier} {c : Fin T.numFaces × Fin 3 → ℕ} {s t : Fin T.numFaces × Fin 3}
    {H : List (Fin T.numFaces × Fin 3)} (hc : T.CrossesAlong γ c 0 s H 1 t)
    {Γ : ℝ → T.CrossingSpace T.freeSheets} (hΓ : ContinuousOn Γ (Icc 0 1))
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, (T.crossingProj T.freeSheets (Γ u)).1 = γ u)
    (hends : Γ 0 = G 1 ∧ Γ 1 = G (-1) ∨ Γ 0 = G (-1) ∧ Γ 1 = G 1) :
    T.gluing.HasBoundaryChain c := by
  have key : ∀ {g : ℝ → S.carrier} {G : ℝ → T.CrossingSpace T.freeSheets},
      T.IsBoundaryPathLift g G → (∀ p ∈ Icc (-1 : ℝ) 1, g p ∈ S.marked → Good g T p) →
      (Γ 0 = G 1 ∧ Γ 1 = G (-1) ∨ Γ 0 = G (-1) ∧ Γ 1 = G 1) →
      T.gluing.HasBoundaryChain c := by
    intro g G hB hgood hends
    rcases hends with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · exact hB.hasBoundaryChain_of_good hG hgood hc hΓ hp h₀ h₁
    obtain ⟨H', hc'⟩ := hc.reverse
    rw [sub_self, sub_zero] at hc'
    have hm : MapsTo (fun u : ℝ => 1 - u) (Icc 0 1) (Icc 0 1) :=
      fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
    exact hB.hasBoundaryChain_of_good hG hgood hc'
      (hΓ.comp (by fun_prop) hm : ContinuousOn (fun u => Γ (1 - u)) _) (fun u hu => hp _ (hm hu))
      (by simpa using h₁) (by simpa using h₀)
  by_cases hgood : ∀ p ∈ Icc (-1 : ℝ) 1, g p ∈ S.marked → Good g T p
  · exact key hB hgood hends
  push Not at hgood
  obtain ⟨p₀, hp₀, hp₀m, hbad⟩ := hgood
  refine key hB.comp_neg (fun p hp hpm => ?_) (by simpa using hends.symm)
  have hp' : -p ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  obtain ⟨h, h', n, n', ε, -, -, -, -, hb, hb', -, -, ht, ht', hor⟩ :=
    hB.exists_tails hp' hpm
  rcases hor with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · exact absurd ((hB.good_iff hp' hpm hp₀ hp₀m).1 ⟨h, hb, ht⟩) hbad
  · refine ⟨h', hb', fun δ hδ => ?_⟩
    exact (tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto p).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun x (hx : x < p) => show -p < -x by linarith⟩).eventually
      (ht' δ hδ)

end IsBoundaryPathLift

end Canon.IdealTriangulation

end
