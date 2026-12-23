/-
An isotopy of plane diagrams of tangles creates and removes no crossings.
-/
import Canon.Lemmas.Tangle.IsolatedCrossings
import Canon.Lemmas.Tangle.DiagramChain
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Crossings along an isotopy of plane diagrams

An isotopy of plane diagrams of tangles is a smooth family of tangles in generic position.  Along
such a family the diagram keeps its combinatorial structure; here the first consequence is
proved: no crossing is created and no crossing is removed, so a diagram without crossings is
never isotopic to a diagram with crossings, although the two tangles may well be isotopic (a
strand with a curl and a straight strand, say).  This separates isotopies of diagrams from
isotopies of tangles.

The proof follows the set of the parameters of the family at which the diagram has a crossing.
It is open: a crossing of a generic projection is a transversal double point, and it persists in
the nearby members by the inverse function theorem.  Its complement is open as well: the points
of a diagram without crossings are the points of its components, each met once, a projection
without cusps is locally injective, uniformly in the parameter of the family, and the parameter
domain is compact.  The real line is connected.

## Main results

* `TangleB.IsSmoothFamily.eventually_crossings_eq_empty`: having no crossing is an open condition
  in a smooth family of tangles, at a member whose projection has no cusp.
* `TangleB.IsSmoothFamily.eventually_crossings_nonempty`: having a crossing is an open condition
  in a smooth family of tangles, at a member in generic position.
* `TangleB.DiagramIsotopic.crossings_nonempty_iff`: two tangles with isotopic plane diagrams both
  have crossings or both have none.
* `TangleB.not_diagramIsotopic_of_crossings`: a diagram without crossings is not isotopic to a
  diagram with a crossing.
-/

open Set Filter
open scoped ContDiff Topology

namespace TangleB

variable {a c : ℕ}

/-- The components of the members of a family of tangles, as maps of the two variables: the
parameter of the family and the parameter of the component. -/
def familyComp (F : ℝ → TangleB a c) (κ : Fin a ⊕ Fin c) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (F p.1).comp κ p.2

/-- The components of a smooth family of tangles are smooth in the two variables together. -/
theorem IsSmoothFamily.contDiff_familyComp {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (κ : Fin a ⊕ Fin c) : ContDiff ℝ ∞ (familyComp F κ) := by
  rcases κ with i | j
  · exact hF.2.2.1 i
  · exact hF.2.2.2 j

/-- A map of two variables whose derivative in the second variable does not vanish at a point is
injective in the second variable near that point, uniformly in the first: two points close to
the given one with the same first coordinate and the same image are equal. -/
theorem eventually_eq_of_hasStrictFDerivAt_snd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ × ℝ → E} {g' : ℝ × ℝ →L[ℝ] E} {s₀ t₀ : ℝ}
    (hg : HasStrictFDerivAt g g' (s₀, t₀)) (hv : g' (0, 1) ≠ 0) :
    ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (s₀, t₀, t₀), g (q.1, q.2.1) = g (q.1, q.2.2) → q.2.1 = q.2.2 := by
  have hpos : 0 < ‖g' (0, 1)‖ / 2 := by positivity
  have hbound := hg.isLittleO.bound hpos
  have htend : Tendsto (fun q : ℝ × ℝ × ℝ => ((q.1, q.2.1), (q.1, q.2.2)))
      (𝓝 (s₀, t₀, t₀)) (𝓝 ((s₀, t₀), (s₀, t₀))) := by
    have : Continuous fun q : ℝ × ℝ × ℝ => ((q.1, q.2.1), (q.1, q.2.2)) := by fun_prop
    exact this.tendsto _
  filter_upwards [htend.eventually hbound] with q hq h
  rw [h, sub_self, zero_sub, norm_neg] at hq
  have e : ((q.1, q.2.1) : ℝ × ℝ) - (q.1, q.2.2) = (q.2.1 - q.2.2) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [e, map_smul, norm_smul] at hq
  have hn : ‖(q.2.1 - q.2.2) • ((0 : ℝ), (1 : ℝ))‖ = ‖q.2.1 - q.2.2‖ := by
    rw [norm_smul]
    simp [Prod.norm_def]
  rw [hn] at hq
  by_contra hne
  have hd : 0 < ‖q.2.1 - q.2.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hgt : 0 < ‖g' (0, 1)‖ := norm_pos_iff.2 hv
  nlinarith

/-- The projections of the components of a smooth family of tangles are smooth in the two
variables together. -/
theorem IsSmoothFamily.contDiff_proj_familyComp {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (κ : Fin a ⊕ Fin c) : ContDiff ℝ ∞ fun p : ℝ × ℝ => proj (familyComp F κ p) :=
  (hF.contDiff_familyComp κ).fst.prodMk (hF.contDiff_familyComp κ).snd.snd

/-- The derivative of the projection of a component of a smooth family in the direction of the
parameter of the component is the projection of the velocity of the component. -/
theorem IsSmoothFamily.fderiv_proj_familyComp_snd {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (κ : Fin a ⊕ Fin c) (s₀ t₀ : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => proj (familyComp F κ p)) (s₀, t₀) (0, 1) =
      proj (deriv ((F s₀).comp κ) t₀) := by
  have hg : HasFDerivAt (fun p : ℝ × ℝ => proj (familyComp F κ p))
      (fderiv ℝ (fun p : ℝ × ℝ => proj (familyComp F κ p)) (s₀, t₀)) (s₀, t₀) :=
    ((hF.contDiff_proj_familyComp κ).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hγ : HasDerivAt (fun τ : ℝ => ((s₀, τ) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) t₀ :=
    (hasDerivAt_const t₀ s₀).prodMk (hasDerivAt_id t₀)
  have h1 := hg.comp_hasDerivAt t₀ hγ
  have h2 : HasDerivAt (fun τ : ℝ => proj ((F s₀).comp κ τ)) (proj (deriv ((F s₀).comp κ) t₀)) t₀ :=
    ((F s₀).hasStrictDerivAt_proj_comp κ t₀).hasDerivAt
  exact h1.unique h2

/-- **Having no crossing is an open condition** in a smooth family of tangles: if the projection
of the member at `s₀` has no cusp and no double point, the members at the parameters close to
`s₀` have no double point either. -/
theorem IsSmoothFamily.eventually_crossings_eq_empty {F : ℝ → TangleB a c}
    (hF : IsSmoothFamily F) {s₀ : ℝ} (hcusp : ∀ j ∈ (F s₀).jets, proj j.2 ≠ 0)
    (h0 : (F s₀).crossings = ∅) : ∀ᶠ s in 𝓝 s₀, (F s).crossings = ∅ := by
  have hc : ∀ κ : Fin a ⊕ Fin c, Continuous fun p : ℝ × ℝ => proj (familyComp F κ p) :=
    fun κ => (hF.contDiff_proj_familyComp κ).continuous
  have key : ∀ κ κ' : Fin a ⊕ Fin c, ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (s₀, y),
        proj (familyComp F κ (q.1, q.2.1)) = proj (familyComp F κ' (q.1, q.2.2)) →
          familyComp F κ (q.1, q.2.1) = familyComp F κ' (q.1, q.2.2) := by
    rintro κ κ' ⟨t, t'⟩ ⟨ht, ht'⟩
    by_cases h1 : proj (familyComp F κ (s₀, t)) = proj (familyComp F κ' (s₀, t'))
    · have h2 : familyComp F κ (s₀, t) = familyComp F κ' (s₀, t') := by
        by_contra hne
        have hmem : proj (familyComp F κ (s₀, t)) ∈ (F s₀).crossings :=
          ⟨_, (F s₀).mem_carrier_iff_comp.2 ⟨κ, t, ht, rfl⟩, _,
            (F s₀).mem_carrier_iff_comp.2 ⟨κ', t', ht', rfl⟩, hne, rfl, h1.symm⟩
        rw [h0] at hmem
        exact hmem
      obtain ⟨rfl, n, hn, hper⟩ : κ = κ' ∧ ∃ n : ℤ, t' + n = t ∧
          ∀ s u, familyComp F κ (s, u + n) = familyComp F κ (s, u) := by
        rcases κ with i | j <;> rcases κ' with i' | j'
        · obtain ⟨rfl, rfl⟩ := (F s₀).arc_injective i i' t ht t' ht' h2
          exact ⟨rfl, 0, by simp, fun s u => by simp⟩
        · exact absurd h2 ((F s₀).arc_ne_circle i j' t ht t')
        · exact absurd h2.symm ((F s₀).arc_ne_circle i' j t' ht' t)
        · obtain ⟨rfl, n, hn⟩ := (F s₀).circle_eq_imp h2
          refine ⟨rfl, n, by linarith, fun s u => ?_⟩
          have hp := ((F s).circle_periodic j).int_mul n u
          rw [mul_one] at hp
          exact hp
      have hv : fderiv ℝ (fun p : ℝ × ℝ => proj (familyComp F κ p)) (s₀, t) (0, 1) ≠ 0 := by
        rw [hF.fderiv_proj_familyComp_snd κ s₀ t]
        exact hcusp _ ((F s₀).mem_jets_iff_comp.2 ⟨κ, t, ht, rfl⟩)
      have hinj := eventually_eq_of_hasStrictFDerivAt_snd
        ((hF.contDiff_proj_familyComp κ).hasStrictFDerivAt (x := (s₀, t)) (by simp)) hv
      have htend : Tendsto (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2 + (n : ℝ)))
          (𝓝 (s₀, t, t')) (𝓝 (s₀, t, t)) := by
        have hcont : Continuous fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2 + (n : ℝ)) := by fun_prop
        have := hcont.tendsto (s₀, t, t')
        rwa [hn] at this
      filter_upwards [htend.eventually hinj] with q hq hproj
      have e := hper q.1 q.2.2
      rw [← e] at hproj ⊢
      rw [hq hproj]
    · have hcont : ContinuousAt (fun q : ℝ × ℝ × ℝ =>
          proj (familyComp F κ (q.1, q.2.1)) - proj (familyComp F κ' (q.1, q.2.2))) (s₀, t, t') := by
        have h1' : Continuous fun q : ℝ × ℝ × ℝ => proj (familyComp F κ (q.1, q.2.1)) :=
          (hc κ).comp (by fun_prop)
        have h2' : Continuous fun q : ℝ × ℝ × ℝ => proj (familyComp F κ' (q.1, q.2.2)) :=
          (hc κ').comp (by fun_prop)
        exact (h1'.sub h2').continuousAt
      filter_upwards [hcont.eventually_ne (sub_ne_zero.2 h1)] with q hq h
      exact absurd (sub_eq_zero.2 h) hq
  have hall : ∀ᶠ s in 𝓝 s₀, ∀ κ κ' : Fin a ⊕ Fin c, ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      proj (familyComp F κ (s, y.1)) = proj (familyComp F κ' (s, y.2)) →
        familyComp F κ (s, y.1) = familyComp F κ' (s, y.2) :=
    eventually_all.2 fun κ => eventually_all.2 fun κ' =>
      (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually (key κ κ')
  filter_upwards [hall] with s hs
  rw [eq_empty_iff_forall_notMem]
  rintro x ⟨p, hp, q, hq, hne, hpx, hqx⟩
  obtain ⟨κ, t, ht, rfl⟩ := (F s).mem_carrier_iff_comp.1 hp
  obtain ⟨κ', t', ht', rfl⟩ := (F s).mem_carrier_iff_comp.1 hq
  exact hne (hs κ κ' (t, t') ⟨ht, ht'⟩ (hpx.trans hqx.symm))

/-- A point of a tangle that lies over the same point of the plane as another point of the tangle
is a point of the open box: the end points of the arcs lie over different points. -/
theorem mem_openBox_of_proj_eq_of_ne {T : TangleB a c} {p q : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier)
    (hq : q ∈ T.carrier) (hne : p ≠ q) (h : proj p = proj q) :
    p ∈ openBox T.width T.height := by
  have hx : p.1 = q.1 := (congrArg Prod.fst h : (proj p).1 = (proj q).1)
  have hz : p.2.2 = q.2.2 := (congrArg Prod.snd h : (proj p).2 = (proj q).2)
  rcases T.mem_openBox_or_mem_endLines hp with hb | he
  · exact hb
  · exfalso
    rcases T.mem_openBox_or_mem_endLines hq with hb' | he'
    · obtain ⟨-, -, -, -, h5, h6⟩ := hb'
      rcases he.2.2.2 with h0 | h0
      · rw [← hz, h0] at h5
        exact lt_irrefl _ h5
      · rw [← hz, h0] at h6
        exact lt_irrefl _ h6
    · exact hne (Prod.ext hx (Prod.ext (he.2.2.1.trans he'.2.2.1.symm) hz))

/-- Near a parameter of `[0, 1]` at which a component of one member of a family of tangles is in
the open box of that member, the points of the components of all members of the family are
points of these members. -/
theorem eventually_familyComp_mem_carrier (F : ℝ → TangleB a c) (κ : Fin a ⊕ Fin c) {s₀ t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hb : (F s₀).comp κ t₀ ∈ openBox (F s₀).width (F s₀).height) :
    ∀ᶠ t in 𝓝 t₀, ∀ s, familyComp F κ (s, t) ∈ (F s).carrier := by
  rcases κ with i | j
  · have h0 : t₀ ≠ 0 := by
      rintro rfl
      have he := (F s₀).arc_zero_mem i
      obtain ⟨-, -, -, -, h5, h6⟩ := hb
      rcases he.2.2.2 with h | h
      · exact lt_irrefl _ (h ▸ h5)
      · exact lt_irrefl _ (h ▸ h6)
    have h1 : t₀ ≠ 1 := by
      rintro rfl
      have he := (F s₀).arc_one_mem i
      obtain ⟨-, -, -, -, h5, h6⟩ := hb
      rcases he.2.2.2 with h | h
      · exact lt_irrefl _ (h ▸ h5)
      · exact lt_irrefl _ (h ▸ h6)
    have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝 t₀ :=
      Ioo_mem_nhds (lt_of_le_of_ne ht₀.1 (Ne.symm h0)) (lt_of_le_of_ne ht₀.2 h1)
    filter_upwards [hmem] with t ht s
    exact Or.inl (mem_iUnion.2 ⟨i, t, Ioo_subset_Icc_self ht, rfl⟩)
  · exact Eventually.of_forall fun t s => Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)

/-- **Having a crossing is an open condition** in a smooth family of tangles: if the member at
`s₀` is in generic position and its diagram has a crossing, the diagrams of the members at the
parameters close to `s₀` have a crossing.  A transversal double point persists, by the inverse
function theorem. -/
theorem IsSmoothFamily.eventually_crossings_nonempty {F : ℝ → TangleB a c}
    (hF : IsSmoothFamily F) {s₀ : ℝ} (hgen : (F s₀).HasGenericProjection)
    (h : (F s₀).crossings.Nonempty) : ∀ᶠ s in 𝓝 s₀, (F s).crossings.Nonempty := by
  obtain ⟨x, p, hp, q, hq, hne, hpx, hqx⟩ := h
  have hpb := mem_openBox_of_proj_eq_of_ne hp hq hne (hpx.trans hqx.symm)
  have hqb := mem_openBox_of_proj_eq_of_ne hq hp (Ne.symm hne) (hqx.trans hpx.symm)
  obtain ⟨κ, t₀, ht₀, rfl⟩ := (F s₀).mem_carrier_iff_comp.1 hp
  obtain ⟨κ', t₀', ht₀', rfl⟩ := (F s₀).mem_carrier_iff_comp.1 hq
  have hdet : det2 (proj (deriv ((F s₀).comp κ) t₀)) (proj (deriv ((F s₀).comp κ') t₀')) ≠ 0 :=
    hgen.2.1 _ ((F s₀).mem_jets_iff_comp.2 ⟨κ, t₀, ht₀, rfl⟩) _
      ((F s₀).mem_jets_iff_comp.2 ⟨κ', t₀', ht₀', rfl⟩) hne (hpx.trans hqx.symm)
  set g : ℝ × ℝ → ℝ × ℝ := fun p => proj (familyComp F κ p) with hg
  set g' : ℝ × ℝ → ℝ × ℝ := fun p => proj (familyComp F κ' p) with hg'
  have hgc : ContDiff ℝ ∞ g := hF.contDiff_proj_familyComp κ
  have hgc' : ContDiff ℝ ∞ g' := hF.contDiff_proj_familyComp κ'
  -- the map whose zeros over `s` are the pairs of parameters over one point of the plane
  set Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun r => (r.1, g (r.1, r.2.1) - g' (r.1, r.2.2)) with hΦ
  have hΦc : ContDiff ℝ ∞ Φ := by
    have h1 : ContDiff ℝ ∞ fun r : ℝ × ℝ × ℝ => g (r.1, r.2.1) :=
      hgc.comp (contDiff_fst.prodMk contDiff_snd.fst)
    have h2 : ContDiff ℝ ∞ fun r : ℝ × ℝ × ℝ => g' (r.1, r.2.2) :=
      hgc'.comp (contDiff_fst.prodMk contDiff_snd.snd)
    exact contDiff_fst.prodMk (h1.sub h2)
  set L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := fderiv ℝ Φ (s₀, t₀, t₀') with hL
  have hstrict : HasStrictFDerivAt Φ L (s₀, t₀, t₀') := hΦc.hasStrictFDerivAt (by simp)
  have hfd : HasFDerivAt Φ L (s₀, t₀, t₀') := hstrict.hasFDerivAt
  -- the first coordinate of the derivative
  have hL1 : ∀ w, (L w).1 = w.1 := by
    intro w
    have h1 : HasFDerivAt (fun r : ℝ × ℝ × ℝ => (Φ r).1)
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp L) (s₀, t₀, t₀') := hfd.fst
    have h2 : HasFDerivAt (fun r : ℝ × ℝ × ℝ => (Φ r).1)
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (s₀, t₀, t₀') := hasFDerivAt_fst
    have h3 := h1.unique h2
    exact congrArg (fun A : ℝ × ℝ × ℝ →L[ℝ] ℝ => A w) h3
  -- the derivative in the direction of the first parameter
  have hLt : (L (0, 1, 0)).2 = proj (deriv ((F s₀).comp κ) t₀) := by
    have hγ : HasDerivAt (fun τ : ℝ => ((s₀, τ, t₀') : ℝ × ℝ × ℝ)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) t₀ :=
      (hasDerivAt_const t₀ s₀).prodMk ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ t₀'))
    have h0 : HasDerivAt (fun τ : ℝ => Φ (s₀, τ, t₀')) (L (0, 1, 0)) t₀ :=
      hfd.comp_hasDerivAt t₀ hγ
    have h1 : HasDerivAt (fun τ : ℝ => (Φ (s₀, τ, t₀')).2) (L (0, 1, 0)).2 t₀ := h0.snd
    have h2 : HasDerivAt (fun τ : ℝ => proj ((F s₀).comp κ τ) - g' (s₀, t₀'))
        (proj (deriv ((F s₀).comp κ) t₀)) t₀ :=
      (((F s₀).hasStrictDerivAt_proj_comp κ t₀).hasDerivAt).sub_const _
    exact h1.unique h2
  -- the derivative in the direction of the second parameter
  have hLt' : (L (0, 0, 1)).2 = -proj (deriv ((F s₀).comp κ') t₀') := by
    have hγ : HasDerivAt (fun τ : ℝ => ((s₀, t₀, τ) : ℝ × ℝ × ℝ)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) t₀' :=
      (hasDerivAt_const t₀' s₀).prodMk ((hasDerivAt_const t₀' t₀).prodMk (hasDerivAt_id t₀'))
    have h0 : HasDerivAt (fun τ : ℝ => Φ (s₀, t₀, τ)) (L (0, 0, 1)) t₀' :=
      hfd.comp_hasDerivAt t₀' hγ
    have h1 : HasDerivAt (fun τ : ℝ => (Φ (s₀, t₀, τ)).2) (L (0, 0, 1)).2 t₀' := h0.snd
    have h2 : HasDerivAt (fun τ : ℝ => g (s₀, t₀) - proj ((F s₀).comp κ' τ))
        (-proj (deriv ((F s₀).comp κ') t₀')) t₀' :=
      (((F s₀).hasStrictDerivAt_proj_comp κ' t₀').hasDerivAt).const_sub _
    exact h1.unique h2
  -- the derivative is injective, hence surjective
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨ds, dt, dt'⟩ hw
    have hds : ds = 0 := by
      have := hL1 (ds, dt, dt')
      rw [hw] at this
      exact this.symm
    subst hds
    have hsplit : ((0 : ℝ), dt, dt') = dt • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + dt' • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have h2 : (L (0, dt, dt')).2 = dt • proj (deriv ((F s₀).comp κ) t₀) -
        dt' • proj (deriv ((F s₀).comp κ') t₀') := by
      rw [hsplit, map_add, map_smul, map_smul, Prod.snd_add, Prod.smul_snd, Prod.smul_snd, hLt,
        hLt', smul_neg, sub_eq_add_neg]
    rw [hw] at h2
    set v := proj (deriv ((F s₀).comp κ) t₀) with hv
    set v' := proj (deriv ((F s₀).comp κ') t₀') with hv'
    have e1 : dt * v.1 - dt' * v'.1 = 0 := by
      have := congrArg Prod.fst h2
      simpa using this.symm
    have e2 : dt * v.2 - dt' * v'.2 = 0 := by
      have := congrArg Prod.snd h2
      simpa using this.symm
    have hx : dt * det2 v v' = 0 := by unfold det2; linear_combination v'.2 * e1 - v'.1 * e2
    have hy : dt' * det2 v v' = 0 := by unfold det2; linear_combination v.2 * e1 - v.1 * e2
    have hx0 : dt = 0 := (mul_eq_zero.1 hx).resolve_right hdet
    have hy0 : dt' = 0 := (mul_eq_zero.1 hy).resolve_right hdet
    rw [hx0, hy0]
    rfl
  have hsurj : LinearMap.range (L : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ) = ⊤ :=
    LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 hinj)
  have hmap : map Φ (𝓝 (s₀, t₀, t₀')) = 𝓝 (Φ (s₀, t₀, t₀')) := hstrict.map_nhds_eq_of_surj hsurj
  have hΦ0 : Φ (s₀, t₀, t₀') = (s₀, 0) := by
    have : g (s₀, t₀) = g' (s₀, t₀') := hpx.trans hqx.symm
    simp only [hΦ, this, sub_self]
  -- the good parameters near the crossing
  have hc : ∀ κ : Fin a ⊕ Fin c, Continuous (familyComp F κ) :=
    fun κ => (hF.contDiff_familyComp κ).continuous
  have hU1 : ∀ᶠ r : ℝ × ℝ × ℝ in 𝓝 (s₀, t₀, t₀'),
      familyComp F κ (r.1, r.2.1) ≠ familyComp F κ' (r.1, r.2.2) := by
    have hcont : ContinuousAt (fun r : ℝ × ℝ × ℝ =>
        familyComp F κ (r.1, r.2.1) - familyComp F κ' (r.1, r.2.2)) (s₀, t₀, t₀') := by
      have h1' : Continuous fun r : ℝ × ℝ × ℝ => familyComp F κ (r.1, r.2.1) :=
        (hc κ).comp (by fun_prop)
      have h2' : Continuous fun r : ℝ × ℝ × ℝ => familyComp F κ' (r.1, r.2.2) :=
        (hc κ').comp (by fun_prop)
      exact (h1'.sub h2').continuousAt
    filter_upwards [hcont.eventually_ne (sub_ne_zero.2 hne)] with r hr h
    exact hr (sub_eq_zero.2 h)
  have hU2 : ∀ᶠ r : ℝ × ℝ × ℝ in 𝓝 (s₀, t₀, t₀'),
      ∀ s, familyComp F κ (s, r.2.1) ∈ (F s).carrier := by
    have htend : Tendsto (fun r : ℝ × ℝ × ℝ => r.2.1) (𝓝 (s₀, t₀, t₀')) (𝓝 t₀) :=
      (continuous_snd.fst : Continuous fun r : ℝ × ℝ × ℝ => r.2.1).tendsto _
    exact htend.eventually (eventually_familyComp_mem_carrier F κ ht₀ hpb)
  have hU3 : ∀ᶠ r : ℝ × ℝ × ℝ in 𝓝 (s₀, t₀, t₀'),
      ∀ s, familyComp F κ' (s, r.2.2) ∈ (F s).carrier := by
    have htend : Tendsto (fun r : ℝ × ℝ × ℝ => r.2.2) (𝓝 (s₀, t₀, t₀')) (𝓝 t₀') :=
      (continuous_snd.snd : Continuous fun r : ℝ × ℝ × ℝ => r.2.2).tendsto _
    exact htend.eventually (eventually_familyComp_mem_carrier F κ' ht₀' hqb)
  have hU : {r : ℝ × ℝ × ℝ | familyComp F κ (r.1, r.2.1) ≠ familyComp F κ' (r.1, r.2.2) ∧
      (∀ s, familyComp F κ (s, r.2.1) ∈ (F s).carrier) ∧
      ∀ s, familyComp F κ' (s, r.2.2) ∈ (F s).carrier} ∈ 𝓝 (s₀, t₀, t₀') := by
    filter_upwards [hU1, hU2, hU3] with r h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have himg := image_mem_map (m := Φ) hU
  rw [hmap, hΦ0] at himg
  have htend : Tendsto (fun s : ℝ => ((s, 0) : ℝ × ℝ × ℝ)) (𝓝 s₀) (𝓝 (s₀, 0)) :=
    (by fun_prop : Continuous fun s : ℝ => ((s, 0) : ℝ × ℝ × ℝ)).tendsto _
  filter_upwards [htend.eventually himg] with s hs
  obtain ⟨r, ⟨hr1, hr2, hr3⟩, hr⟩ := hs
  have e1 : r.1 = s := congrArg Prod.fst hr
  have e2 : g (r.1, r.2.1) - g' (r.1, r.2.2) = 0 := congrArg Prod.snd hr
  rw [e1] at e2 hr1
  exact ⟨proj (familyComp F κ (s, r.2.1)), _, hr2 s, _, hr3 s, hr1, rfl, (sub_eq_zero.1 e2).symm⟩

/-- **An isotopy of plane diagrams creates and removes no crossings**: if two tangles have
isotopic plane diagrams, then both diagrams have a crossing or neither has.  Along the family of
generic projections the set of parameters with a crossing is open and closed. -/
theorem DiagramIsotopic.crossings_nonempty_iff {T T' : TangleB a c} (h : T.DiagramIsotopic T') :
    T.crossings.Nonempty ↔ T'.crossings.Nonempty := by
  obtain ⟨-, -, F, hF, -, hgen, -, -, h0, h1⟩ := h
  have hcr : ∀ {T₁ T₂ : TangleB a c}, T₁.carrier = T₂.carrier → T₁.crossings = T₂.crossings := by
    intro T₁ T₂ e
    unfold crossings
    rw [e]
  rw [← hcr h0, ← hcr h1]
  have hopen : IsOpen {s | (F s).crossings.Nonempty} := by
    rw [isOpen_iff_eventually]
    intro s hs
    exact hF.eventually_crossings_nonempty (hgen s) hs
  have hclosed : IsClosed {s | (F s).crossings.Nonempty} := by
    rw [← isOpen_compl_iff, isOpen_iff_eventually]
    intro s hs
    filter_upwards [hF.eventually_crossings_eq_empty (hgen s).1 (not_nonempty_iff_eq_empty.1 hs)]
      with u hu
    exact not_nonempty_iff_eq_empty.2 hu
  have key : ∀ s u : ℝ, (F s).crossings.Nonempty → (F u).crossings.Nonempty := by
    intro s u hs
    rcases isClopen_iff.1 (⟨hclosed, hopen⟩ : IsClopen {s | (F s).crossings.Nonempty}) with he | he
    · have hmem : s ∈ {s | (F s).crossings.Nonempty} := hs
      rw [he] at hmem
      exact absurd hmem (notMem_empty s)
    · have hmem : u ∈ {s | (F s).crossings.Nonempty} := by
        rw [he]
        exact mem_univ u
      exact hmem
  exact ⟨key 0 1, key 1 0⟩

/-- A plane diagram without crossings is not isotopic to a plane diagram with a crossing. -/
theorem not_diagramIsotopic_of_crossings {T T' : TangleB a c} (h0 : T.crossings = ∅)
    (h1 : T'.crossings.Nonempty) : ¬ T.DiagramIsotopic T' := by
  intro h
  have h2 := h.crossings_nonempty_iff.2 h1
  rw [h0] at h2
  exact not_nonempty_empty h2

end TangleB
