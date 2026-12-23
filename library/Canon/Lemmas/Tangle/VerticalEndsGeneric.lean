/-
A tangle in generic position is carried, by an isotopy of plane diagrams that keeps track of the
parametrisations, to a tangle whose arcs are vertical near their end points.
-/
import Canon.Lemmas.Tangle.LocalChange
import Canon.Lemmas.Tangle.TransversalEnds
import Canon.Lemmas.Tangle.CarrierInvariance
import Canon.Lemmas.Tangle.DiagramIsotopyCrossings

/-!
# Vertical ends in generic position

An arc of a tangle in generic position may be tangent to the face of the box on which it ends, or
meet it at an angle.  This file straightens the arcs near their end points without leaving
generic position: every tangle in generic position is joined, by a smooth family of tangles in
generic position with fixed end points, to a tangle whose arcs are vertical near their end points
(`TangleB.HasGenericProjection.exists_genericJoined_hasVerticalEnds`).

Over a small disc round the projection of an end point lies nothing of the tangle except the
beginning of the arc that ends there.  One end point is treated at a time, in two stages.  Where
the arc is tangent to the face its projection is a graph over the `x`-axis, and a small change of
the heights makes the arc transversal to the face.  Where the arc is transversal to the face its
projection is a graph over the `z`-axis, and the coordinates `x - x₀` and `y` are scaled down to
zero near the end point.  Both stages change one arc near one end, keep the coordinate over which
the projection is a graph, and stay over the small disc (`TangleB.exists_replaceArc`), so that the
projection gets no new double point.

## Main statements

* `TangleB.GenericJoined.trans`: isotopies of plane diagrams with parameters compose.
* `TangleB.exists_replaceArc`: replacing the beginning of an arc of a tangle in generic position.
* `TangleB.HasGenericProjection.exists_genericJoined_hasVerticalEnds`: vertical ends.
-/

open Set Filter Topology
open scoped ContDiff

namespace TangleB

variable {k l : ℕ}

/-! ### Isotopies of plane diagrams with parameters -/

/-- A tangle in generic position is joined to itself. -/
theorem GenericJoined.refl {T : TangleB k l} (hT : T.HasGenericProjection) : T.GenericJoined T :=
  ⟨fun _ => T, isSmoothFamily_const T, hasFixedEnds_const T, fun _ _ => hT, IsReparam.refl T,
    IsReparam.refl T⟩

/-- The tangle at the end of an isotopy of plane diagrams is in generic position. -/
theorem GenericJoined.hasGenericProjection {T T' : TangleB k l} (h : T.GenericJoined T') :
    T'.HasGenericProjection := by
  obtain ⟨F, -, -, hg, -, h1⟩ := h
  exact h1.hasGenericProjection (hg 1 ⟨zero_le_one, le_rfl⟩)

/-- Isotopies of plane diagrams that keep track of the parametrisations compose. -/
theorem GenericJoined.trans {T T' T'' : TangleB k l} (h₁ : T.GenericJoined T')
    (h₂ : T'.GenericJoined T'') : T.GenericJoined T'' := by
  obtain ⟨F, hF, hE, hg, h0, h1⟩ := h₁
  obtain ⟨G, hG, hE', hg', h0', h1'⟩ := h₂
  -- both families are slowed down so that all their members are in generic position
  have hρ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hmem : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hR : (F (Real.smoothTransition 1)).IsReparam (G (Real.smoothTransition 0)) := by
    rw [Real.smoothTransition.one, Real.smoothTransition.zero]
    exact h1.trans h0'
  obtain ⟨H, hH, hH0, hH1, hHE, hHm⟩ := (hF.comp hρ).exists_concat_members (hG.comp hρ) hR
  refine ⟨H, hH, hHE (hE.comp _) (hE'.comp _), fun u _ => ?_, ?_, ?_⟩
  · rcases hHm u with ⟨v, hv⟩ | ⟨v, hv⟩
    · exact hv.hasGenericProjection (hg _ (hmem v))
    · exact hv.hasGenericProjection (hg' _ (hmem v))
  · rw [hH0]
    show T.IsReparam (F (Real.smoothTransition 0))
    rw [Real.smoothTransition.zero]
    exact h0
  · refine hH1.trans ?_
    show (G (Real.smoothTransition 1)).IsReparam T''
    rw [Real.smoothTransition.one]
    exact h1'

/-! ### Replacing the beginning of an arc -/

/-- Replacing a piece of an arc of a tangle in generic position.  Let `g` be a linear coordinate
of the plane of the diagram, and let the curve `α` agree with the arc `i` of `T` outside the closed
set `J` of parameters and have the same coordinate `g` as this arc everywhere.  Suppose that over
the region `D` of the plane lies nothing of `T` but points of the arc `i` with parameters in
`J₁ ⊇ J`, that on `J₁` the coordinate `g` of the arc `i` is injective with nonzero derivative, and
that the points of `α` with parameters in `J` lie over `D` and, apart from the end points, in the
open box.  Then `T` with the arc `i` replaced by `α` is a tangle in generic position. -/
theorem exists_replaceArc {T : TangleB k l} (hT : T.HasGenericProjection) (i : Fin k)
    {α : ℝ → ℝ × ℝ × ℝ} (hα : ContDiff ℝ ∞ α) {J J₁ : Set ℝ} {D : Set (ℝ × ℝ)}
    {g : ℝ × ℝ × ℝ →L[ℝ] ℝ} (hg : ∀ p q, proj p = proj q → g p = g q)
    (hJ : IsClosed J) (hJJ₁ : J ⊆ J₁) (hout : ∀ t, t ∉ J → α t = T.arc i t)
    (hD : ∀ t ∈ J, t ∈ Icc (0 : ℝ) 1 → proj (α t) ∈ D)
    (honly : ∀ p ∈ T.carrier, proj p ∈ D → ∃ t ∈ J₁, p = T.arc i t)
    (hgα : ∀ t, g (α t) = g (T.arc i t))
    (hinj : InjOn (fun t => g (T.arc i t)) J₁)
    (hder : ∀ t ∈ J₁, g (deriv (T.arc i) t) ≠ 0)
    (hbox : ∀ t ∈ J, t ∈ Ioo (0 : ℝ) 1 → α t ∈ openBox T.width T.height)
    (h0 : α 0 = T.arc i 0) (h1 : α 1 = T.arc i 1) :
    ∃ T' : TangleB k l, T'.width = T.width ∧ T'.height = T.height ∧
      T'.arc = Function.update T.arc i α ∧ T'.circle = T.circle ∧ T'.HasGenericProjection := by
  classical
  obtain ⟨arc', harc'⟩ : ∃ arc' : Fin k → ℝ → ℝ × ℝ × ℝ, arc' = Function.update T.arc i α :=
    ⟨_, rfl⟩
  have hi : arc' i = α := by rw [harc', Function.update_self]
  have hne : ∀ i', i' ≠ i → arc' i' = T.arc i' := fun i' h => by
    rw [harc', Function.update_of_ne h]
  -- the velocity of the new arc
  have hgd : ∀ t, g (deriv α t) = g (deriv (T.arc i) t) := by
    intro t
    have e1 : HasDerivAt (fun t => g (α t)) (g (deriv α t)) t :=
      g.hasFDerivAt.comp_hasDerivAt t ((hα.differentiable (by simp)) t).hasDerivAt
    have e2 : HasDerivAt (fun t => g (T.arc i t)) (g (deriv (T.arc i) t)) t :=
      g.hasFDerivAt.comp_hasDerivAt t
        (((T.arc_contDiff i).differentiable (by simp)) t).hasDerivAt
    rw [show (fun t => g (α t)) = fun t => g (T.arc i t) from funext hgα] at e1
    exact e1.unique e2
  have hdout : ∀ t, t ∉ J → deriv α t = deriv (T.arc i) t := by
    intro t ht
    have h : α =ᶠ[𝓝 t] T.arc i := by
      filter_upwards [hJ.isOpen_compl.mem_nhds ht] with s hs using hout s hs
    exact h.deriv_eq
  have hpg : ∀ v, g v ≠ 0 → proj v ≠ 0 := by
    intro v hv h
    refine hv ?_
    rw [hg v 0 h, map_zero]
  have arc_mem : ∀ i', ∀ t ∈ Icc (0 : ℝ) 1, T.arc i' t ∈ T.carrier := fun i' t ht =>
    Or.inl (mem_iUnion.2 ⟨i', t, ht, rfl⟩)
  have circle_mem : ∀ j t, T.circle j t ∈ T.carrier := fun j t =>
    Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)
  -- a point of the old tangle under or over a new point is the old point with the same parameter
  have hC : ∀ t ∈ J, t ∈ Icc (0 : ℝ) 1 → ∀ p ∈ T.carrier, proj p = proj (α t) →
      p = T.arc i t := by
    intro t ht ht01 p hp hpt
    obtain ⟨s, hs, rfl⟩ := honly p hp (by rw [hpt]; exact hD t ht ht01)
    have e : g (T.arc i s) = g (T.arc i t) := by
      rw [← hgα t]
      exact hg _ _ hpt
    rw [hinj hs (hJJ₁ ht) e]
  -- two new points over the same point of the plane have the same parameter
  have hnn : ∀ t ∈ J, ∀ t' ∈ J, proj (α t) = proj (α t') → t = t' := by
    intro t ht t' ht' h
    refine hinj (hJJ₁ ht) (hJJ₁ ht') ?_
    show g (T.arc i t) = g (T.arc i t')
    rw [← hgα t, ← hgα t']
    exact hg _ _ h
  -- every parameter is new, or old with the old point and velocity
  have hcase : ∀ i' t, (i' = i ∧ t ∈ J) ∨
      ((i' = i → t ∉ J) ∧ arc' i' t = T.arc i' t ∧ deriv (arc' i') t = deriv (T.arc i') t) := by
    intro i' t
    by_cases hi' : i' = i
    · by_cases ht : t ∈ J
      · exact Or.inl ⟨hi', ht⟩
      · refine Or.inr ⟨fun _ => ht, ?_, ?_⟩
        · rw [hi', hi, hout t ht]
        · rw [hi', hi, hdout t ht]
    · exact Or.inr ⟨fun h => absurd h hi', by rw [hne i' hi'], by rw [hne i' hi']⟩
  obtain ⟨T', hT'w, hT'h, hT'a, hT'c⟩ : ∃ T' : TangleB k l, T'.width = T.width ∧
      T'.height = T.height ∧ T'.arc = arc' ∧ T'.circle = T.circle := by
    refine ⟨{
      width := T.width
      height := T.height
      width_pos := T.width_pos
      height_pos := T.height_pos
      arc := arc'
      circle := T.circle
      arc_contDiff := fun i' => by
        by_cases hi' : i' = i
        · rw [hi', hi]
          exact hα
        · rw [hne i' hi']
          exact T.arc_contDiff i'
      circle_contDiff := T.circle_contDiff
      circle_periodic := T.circle_periodic
      arc_deriv_ne_zero := fun i' t ht => by
        rcases hcase i' t with ⟨hi', hJt⟩ | ⟨-, -, hd⟩
        · rw [hi', hi]
          intro h
          exact hder t (hJJ₁ hJt) (by rw [← hgd, h, map_zero])
        · rw [hd]
          exact T.arc_deriv_ne_zero i' t ht
      circle_deriv_ne_zero := T.circle_deriv_ne_zero
      arc_injective := fun i' i'' t ht t' ht' heq => by
        rcases hcase i' t with ⟨hi', hJt⟩ | ⟨hn, he, -⟩ <;>
          rcases hcase i'' t' with ⟨hi'', hJt'⟩ | ⟨hn', he', -⟩
        · rw [hi', hi'', hi] at heq
          exact ⟨hi'.trans hi''.symm, hnn t hJt t' hJt' (congrArg proj heq)⟩
        · rw [hi', hi, he'] at heq
          have e := hC t hJt ht _ (arc_mem i'' t' ht') (congrArg proj heq.symm)
          obtain ⟨e1, e2⟩ := T.arc_injective _ _ _ ht' _ ht e
          exact absurd (e2 ▸ hJt) (hn' e1)
        · rw [hi'', hi, he] at heq
          have e := hC t' hJt' ht' _ (arc_mem i' t ht) (congrArg proj heq)
          obtain ⟨e1, e2⟩ := T.arc_injective _ _ _ ht _ ht' e
          exact absurd (e2 ▸ hJt') (hn e1)
        · rw [he, he'] at heq
          exact T.arc_injective i' i'' t ht t' ht' heq
      circle_injective := T.circle_injective
      arc_ne_circle := fun i' j t ht t' heq => by
        rcases hcase i' t with ⟨hi', hJt⟩ | ⟨-, he, -⟩
        · rw [hi', hi] at heq
          have e := hC t hJt ht _ (circle_mem j t') (congrArg proj heq.symm)
          exact T.arc_ne_circle i j t ht t' e.symm
        · rw [he] at heq
          exact T.arc_ne_circle i' j t ht t' heq
      arc_mem_openBox := fun i' t ht => by
        rcases hcase i' t with ⟨hi', hJt⟩ | ⟨-, he, -⟩
        · rw [hi', hi]
          exact hbox t hJt ht
        · rw [he]
          exact T.arc_mem_openBox i' t ht
      circle_mem_openBox := T.circle_mem_openBox
      arc_zero_mem := fun i' => by
        by_cases hi' : i' = i
        · rw [hi', hi, h0]
          exact T.arc_zero_mem i
        · rw [hne i' hi']
          exact T.arc_zero_mem i'
      arc_one_mem := fun i' => by
        by_cases hi' : i' = i
        · rw [hi', hi, h1]
          exact T.arc_one_mem i
        · rw [hne i' hi']
          exact T.arc_one_mem i' }, rfl, rfl, rfl, rfl⟩
  refine ⟨T', hT'w, hT'h, hT'a.trans harc', hT'c, ?_⟩
  -- the points of the new tangle are new, or old points away from the replaced piece
  have hcar : ∀ p ∈ T'.carrier, (∃ t ∈ J, t ∈ Icc (0 : ℝ) 1 ∧ p = α t) ∨
      (p ∈ T.carrier ∧ ∀ t ∈ J, t ∈ Icc (0 : ℝ) 1 → p ≠ T.arc i t) := by
    rintro p (hp | hp)
    · obtain ⟨i', t, ht, rfl⟩ := mem_iUnion.1 hp
      rw [hT'a]
      rcases hcase i' t with ⟨hi', hJt⟩ | ⟨hn, he, -⟩
      · exact Or.inl ⟨t, hJt, ht, by rw [hi', hi]⟩
      · rw [he]
        refine Or.inr ⟨arc_mem i' t ht, fun s hs hs01 h => ?_⟩
        obtain ⟨e1, e2⟩ := T.arc_injective _ _ _ ht _ hs01 h
        exact hn e1 (e2 ▸ hs)
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
      rw [hT'c]
      exact Or.inr ⟨circle_mem j t, fun s _ hs01 h => T.arc_ne_circle i j s hs01 t h.symm⟩
  -- a new point is alone over its projection
  have hpair : ∀ p ∈ T'.carrier, ∀ q ∈ T'.carrier, proj p = proj q →
      (∃ t ∈ J, t ∈ Icc (0 : ℝ) 1 ∧ p = α t) → p = q := by
    rintro p - q hq hpq ⟨t, ht, ht01, rfl⟩
    rcases hcar q hq with ⟨t', ht', -, rfl⟩ | ⟨hqc, hqn⟩
    · rw [hnn t ht t' ht' hpq]
    · exact absurd (hC t ht ht01 q hqc hpq.symm) (hqn t ht ht01)
  -- the points with velocities of the new tangle
  have hjet : ∀ j ∈ T'.jets, proj j.2 ≠ 0 ∧ j.1 ∈ T'.carrier ∧
      ((∃ t ∈ J, t ∈ Icc (0 : ℝ) 1 ∧ j.1 = α t) ∨ j ∈ T.jets) := by
    rintro j (⟨i', t, ht, rfl⟩ | ⟨k', t, rfl⟩)
    · have hc : T'.arc i' t ∈ T'.carrier := Or.inl (mem_iUnion.2 ⟨i', t, ht, rfl⟩)
      rcases hcase i' t with ⟨hi', hJt⟩ | ⟨-, he, hd⟩
      · refine ⟨?_, hc, Or.inl ⟨t, hJt, ht, by rw [hT'a, hi', hi]⟩⟩
        show proj (deriv (T'.arc i') t) ≠ 0
        rw [hT'a, hi', hi]
        exact hpg _ (by rw [hgd]; exact hder t (hJJ₁ hJt))
      · have hj : (T'.arc i' t, deriv (T'.arc i') t) ∈ T.jets := by
          rw [hT'a, he, hd]
          exact Or.inl ⟨i', t, ht, rfl⟩
        exact ⟨hT.1 _ hj, hc, Or.inr hj⟩
    · have hj : (T'.circle k' t, deriv (T'.circle k') t) ∈ T.jets := by
        rw [hT'c]
        exact Or.inr ⟨k', t, rfl⟩
      exact ⟨hT.1 _ hj, Or.inr (mem_iUnion.2 ⟨k', t, rfl⟩), Or.inr hj⟩
  refine ⟨fun j hj => (hjet j hj).1, fun j hj j' hj' hjj hp => ?_,
    fun p hp q hq r hr hpq hqr => ?_⟩
  · obtain ⟨-, hc, hj1⟩ := hjet j hj
    obtain ⟨-, hc', hj1'⟩ := hjet j' hj'
    rcases hj1 with hnew | hold
    · exact absurd (hpair _ hc _ hc' hp hnew) hjj
    · rcases hj1' with hnew' | hold'
      · exact absurd (hpair _ hc' _ hc hp.symm hnew').symm hjj
      · exact hT.2.1 j hold j' hold' hjj hp
  · rcases hcar p hp with hnew | ⟨hpc, -⟩
    · exact Or.inl (hpair p hp q hq hpq hnew)
    · rcases hcar q hq with hnew | ⟨hqc, -⟩
      · exact Or.inr (Or.inl (hpair q hq r hr hqr hnew))
      · rcases hcar r hr with hnew | ⟨hrc, -⟩
        · exact Or.inr (Or.inl (hpair r hr q hq hqr.symm hnew).symm)
        · exact hT.2.2 p hpc q hqc r hrc hpq hqr

/-- The family behind `TangleB.exists_replaceArc`: if the curves `T.arc i t + u • B t`, for
`u ∈ [0, 1]`, all satisfy the hypotheses of that lemma, then `T` is joined, through tangles in
generic position, to the tangle with the arc `i` replaced by `T.arc i + B`. -/
theorem exists_genericJoined_add {T : TangleB k l} (hT : T.HasGenericProjection) (i : Fin k)
    {B : ℝ → ℝ × ℝ × ℝ} (hB : ContDiff ℝ ∞ B) {J J₁ : Set ℝ} {D : Set (ℝ × ℝ)}
    {g : ℝ × ℝ × ℝ →L[ℝ] ℝ} (hg : ∀ p q, proj p = proj q → g p = g q)
    (hJ : IsClosed J) (hJJ₁ : J ⊆ J₁) (hout : ∀ t, t ∉ J → B t = 0)
    (hD : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ J, t ∈ Icc (0 : ℝ) 1 → proj (T.arc i t + u • B t) ∈ D)
    (honly : ∀ p ∈ T.carrier, proj p ∈ D → ∃ t ∈ J₁, p = T.arc i t)
    (hgB : ∀ t, g (B t) = 0)
    (hinj : InjOn (fun t => g (T.arc i t)) J₁)
    (hder : ∀ t ∈ J₁, g (deriv (T.arc i) t) ≠ 0)
    (hbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ J, t ∈ Ioo (0 : ℝ) 1 →
      T.arc i t + u • B t ∈ openBox T.width T.height)
    (h0 : B 0 = 0) (h1 : B 1 = 0) :
    ∃ T' : TangleB k l, T.GenericJoined T' ∧ (∀ t, T'.arc i t = T.arc i t + B t) ∧
      ∀ j, j ≠ i → T'.arc j = T.arc j := by
  have hex : ∀ u : ℝ, ∃ T' : TangleB k l, T'.width = T.width ∧ T'.height = T.height ∧
      T'.arc = Function.update T.arc i (fun t => T.arc i t + Real.smoothTransition u • B t) ∧
      T'.circle = T.circle ∧ T'.HasGenericProjection := by
    intro u
    have hu : Real.smoothTransition u ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
    exact exists_replaceArc hT i ((T.arc_contDiff i).add (hB.const_smul _)) hg hJ hJJ₁
      (fun t ht => by rw [hout t ht, smul_zero, add_zero]) (hD _ hu) honly
      (fun t => by rw [map_add, map_smul, hgB, smul_zero, add_zero]) hinj hder (hbox _ hu)
      (by rw [h0, smul_zero, add_zero]) (by rw [h1, smul_zero, add_zero])
  choose F hFw hFh hFa hFc hFg using hex
  have hFi : ∀ u t, (F u).arc i t = T.arc i t + Real.smoothTransition u • B t := fun u t => by
    rw [hFa, Function.update_self]
  have hFne : ∀ u j, j ≠ i → (F u).arc j = T.arc j := fun u j hj => by
    rw [hFa, Function.update_of_ne hj]
  refine ⟨F 1, ⟨F, ?_, ?_, fun u _ => hFg u, ?_, IsReparam.refl _⟩, fun t => ?_,
    fun j hj => hFne 1 j hj⟩
  · refine IsSmoothFamily.of_forall (fun s => (hFw s).trans (hFw 0).symm)
      (fun s => (hFh s).trans (hFh 0).symm) (fun j => ?_) (fun j => ?_)
    · by_cases hj : j = i
      · have e : (fun p : ℝ × ℝ => (F p.1).arc j p.2) = fun p : ℝ × ℝ =>
            T.arc i p.2 + Real.smoothTransition p.1 • B p.2 :=
          funext fun p => by rw [hj, hFi]
        rw [e]
        exact ((T.arc_contDiff i).comp contDiff_snd).add
          ((Real.smoothTransition.contDiff.comp contDiff_fst).smul (hB.comp contDiff_snd))
      · have e : (fun p : ℝ × ℝ => (F p.1).arc j p.2) = fun p : ℝ × ℝ => T.arc j p.2 :=
          funext fun p => by rw [hFne p.1 j hj]
        rw [e]
        exact (T.arc_contDiff j).comp contDiff_snd
    · have e : (fun p : ℝ × ℝ => (F p.1).circle j p.2) = fun p : ℝ × ℝ => T.circle j p.2 :=
        funext fun p => by rw [hFc]
      rw [e]
      exact (T.circle_contDiff j).comp contDiff_snd
  · refine HasFixedEnds.of_forall (fun s j => ?_) (fun s j => ?_)
    · by_cases hj : j = i
      · rw [hj, hFi, hFi, h0, smul_zero, smul_zero]
      · rw [hFne s j hj, hFne 0 j hj]
    · by_cases hj : j = i
      · rw [hj, hFi, hFi, h1, smul_zero, smul_zero]
      · rw [hFne s j hj, hFne 0 j hj]
  · have e : F 0 = T := by
      refine ext_of (hFw 0) (hFh 0) (fun j t => ?_) (fun j t => by rw [hFc])
      by_cases hj : j = i
      · rw [hj, hFi, Real.smoothTransition.zero, zero_smul, add_zero]
      · rw [hFne 0 j hj]
    rw [e]
    exact IsReparam.refl T
  · rw [hFi, Real.smoothTransition.one, one_smul]

/-! ### The neighbourhood of an end point -/

/-- A point of a tangle over the projection of an end point of an arc is this end point. -/
theorem eq_of_proj_eq_arc_end (T : TangleB k l) (i : Fin k) {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier) (h : proj p = proj (T.arc i t₀)) : p = T.arc i t₀ := by
  by_contra hne
  have ht₀' : t₀ ∈ Icc (0 : ℝ) 1 := by rcases ht₀ with rfl | rfl <;> simp
  have hq : T.arc i t₀ ∈ T.carrier := Or.inl (mem_iUnion.2 ⟨i, t₀, ht₀', rfl⟩)
  have he : T.arc i t₀ ∈ endLines T.width T.height := by
    rcases ht₀ with rfl | rfl
    · exact T.arc_zero_mem i
    · exact T.arc_one_mem i
  obtain ⟨-, -, -, -, h5, h6⟩ := mem_openBox_of_proj_eq_of_ne hq hp (Ne.symm hne) h.symm
  rcases he.2.2.2 with h0 | h0
  · rw [h0] at h5
    exact lt_irrefl _ h5
  · rw [h0] at h6
    exact lt_irrefl _ h6

/-- The neighbourhood of an end point of an arc in the diagram.  If the linear coordinate `g` has
nonzero derivative along the arc `i` at its end point of parameter `t₀`, then on a closed interval
of radius `ε₁` round `t₀` the coordinate `g` of the arc is injective with nonzero derivative, and
over a disc of radius `r` round the projection of the end point lies nothing of the tangle but
points of the arc `i` with parameters in that interval; the disc lies between the vertical sides
of the box, and the parameters at distance at most `ε` from `t₀` give points over the disc of half
the radius. -/
theorem exists_endChart (T : TangleB k l) (i : Fin k) {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1)
    {g : ℝ × ℝ × ℝ →L[ℝ] ℝ} (hg : g (deriv (T.arc i) t₀) ≠ 0) :
    ∃ ε₁ r ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε₁ < 1 / 2 ∧ 0 < r ∧ r ≤ T.height ∧
      InjOn (fun t => g (T.arc i t)) (Metric.closedBall t₀ ε₁) ∧
      (∀ t ∈ Metric.closedBall t₀ ε₁, g (deriv (T.arc i) t) ≠ 0) ∧
      (∀ p ∈ T.carrier, proj p ∈ Metric.ball (proj (T.arc i t₀)) r →
        ∃ t ∈ Metric.closedBall t₀ ε₁, p = T.arc i t) ∧
      (∀ q ∈ Metric.ball (proj (T.arc i t₀)) r, 0 < q.1 ∧ q.1 < T.width) ∧
      ∀ t ∈ Metric.closedBall t₀ ε,
        proj (T.arc i t) ∈ Metric.ball (proj (T.arc i t₀)) (r / 2) := by
  have ht₀' : t₀ ∈ Icc (0 : ℝ) 1 := by rcases ht₀ with rfl | rfl <;> simp
  have hdiff : Differentiable ℝ (T.arc i) := (T.arc_contDiff i).differentiable (by simp)
  -- the coordinate has nonzero derivative near the end point
  have hcd : Continuous fun t => g (deriv (T.arc i) t) :=
    g.continuous.comp ((T.arc_contDiff i).continuous_deriv (by simp))
  obtain ⟨ε₀, hε₀, hne0⟩ := Metric.eventually_nhds_iff.1 (hcd.continuousAt.eventually_ne hg)
  obtain ⟨ε₁, hε₁, hε₁0, hε₁2⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < ε₀ ∧ ε₁ < 1 / 2 :=
    ⟨min (ε₀ / 2) (1 / 4), by positivity, (min_le_left _ _).trans_lt (by linarith),
      (min_le_right _ _).trans_lt (by norm_num)⟩
  have hder : ∀ t ∈ Metric.closedBall t₀ ε₁, g (deriv (T.arc i) t) ≠ 0 := fun t ht =>
    hne0 (lt_of_le_of_lt (Metric.mem_closedBall.1 ht) hε₁0)
  have hG : ∀ t, HasDerivAt (fun t => g (T.arc i t)) (g (deriv (T.arc i) t)) t := fun t =>
    g.hasFDerivAt.comp_hasDerivAt t (hdiff t).hasDerivAt
  -- hence it is injective there, by Rolle's theorem
  have hinj : InjOn (fun t => g (T.arc i t)) (Metric.closedBall t₀ ε₁) := by
    have key : ∀ a ∈ Metric.closedBall t₀ ε₁, ∀ b ∈ Metric.closedBall t₀ ε₁, a < b →
        g (T.arc i a) ≠ g (T.arc i b) := by
      intro a ha b hb hab heq
      obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hab
        (fun t _ => (hG t).continuousAt.continuousWithinAt) heq
      rw [(hG c).deriv] at hc0
      rw [Real.closedBall_eq_Icc] at ha hb
      refine hder c ?_ hc0
      rw [Real.closedBall_eq_Icc]
      exact ⟨by linarith [ha.1, hc.1], by linarith [hb.2, hc.2]⟩
    intro a ha b hb heq
    rcases lt_trichotomy a b with h | h | h
    · exact absurd heq (key a ha b hb h)
    · exact h
    · exact absurd heq.symm (key b hb a ha h)
  -- the rest of the tangle is compact and does not meet the vertical line through the end point
  let C : Set (ℝ × ℝ × ℝ) := (⋃ i' ∈ {i' : Fin k | i' ≠ i}, T.arc i' '' Icc (0 : ℝ) 1) ∪
    (T.arc i '' (Icc (0 : ℝ) 1 \ Ioo (t₀ - ε₁) (t₀ + ε₁))) ∪ ⋃ j, range (T.circle j)
  have hC : IsCompact C := by
    refine (IsCompact.union ?_ ?_).union ?_
    · exact (Set.toFinite _).isCompact_biUnion
        (fun i' _ => isCompact_Icc.image (T.arc_contDiff i').continuous)
    · exact (isCompact_Icc.diff isOpen_Ioo).image (T.arc_contDiff i).continuous
    · exact isCompact_iUnion fun j =>
        (T.circle_periodic j).compact_of_continuous one_ne_zero (T.circle_contDiff j).continuous
  have hCc : C ⊆ T.carrier := by
    rintro p ((h | h) | h)
    · simp only [mem_iUnion, mem_image] at h
      obtain ⟨i', -, t', ht', rfl⟩ := h
      exact Or.inl (mem_iUnion.2 ⟨i', t', ht', rfl⟩)
    · obtain ⟨t', ⟨ht', -⟩, rfl⟩ := h
      exact Or.inl (mem_iUnion.2 ⟨i, t', ht', rfl⟩)
    · exact Or.inr h
  have hprojc : Continuous proj := by
    unfold proj
    fun_prop
  have hP : proj (T.arc i t₀) ∉ proj '' C := by
    rintro ⟨p, hp, hpp⟩
    rw [eq_of_proj_eq_arc_end T i ht₀ (hCc hp) hpp] at hp
    rcases hp with (h | h) | h
    · simp only [mem_iUnion, mem_image] at h
      obtain ⟨i', hi', t', ht', heq⟩ := h
      exact hi' (T.arc_injective i' i t' ht' t₀ ht₀' heq).1
    · obtain ⟨t', ⟨ht', hnot⟩, heq⟩ := h
      rw [(T.arc_injective i i t' ht' t₀ ht₀' heq).2] at hnot
      exact hnot ⟨by linarith, by linarith⟩
    · simp only [mem_iUnion, mem_range] at h
      obtain ⟨j, t', heq⟩ := h
      exact T.arc_ne_circle i j t₀ ht₀' t' heq.symm
  obtain ⟨r₀, hr₀, hball⟩ :=
    Metric.mem_nhds_iff.1 ((hC.image hprojc).isClosed.isOpen_compl.mem_nhds hP)
  have he : T.arc i t₀ ∈ endLines T.width T.height := by
    rcases ht₀ with rfl | rfl
    · exact T.arc_zero_mem i
    · exact T.arc_one_mem i
  obtain ⟨r, hr, hrr₀, hrh, hrx, hrw⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ r ≤ T.height ∧
      r ≤ (T.arc i t₀).1 ∧ r ≤ T.width - (T.arc i t₀).1 :=
    ⟨min (min r₀ T.height) (min (T.arc i t₀).1 (T.width - (T.arc i t₀).1)),
      lt_min (lt_min hr₀ T.height_pos) (lt_min he.1 (by linarith [he.2.1])),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  -- the arc stays over the disc of half the radius near the end point
  have hcp : Continuous fun t => proj (T.arc i t) := hprojc.comp (T.arc_contDiff i).continuous
  obtain ⟨ε₂, hε₂, hnear⟩ := Metric.mem_nhds_iff.1
    (hcp.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (proj (T.arc i t₀)) (half_pos hr)))
  refine ⟨ε₁, r, min (ε₂ / 2) ε₁, lt_min (half_pos hε₂) hε₁, min_le_right _ _, hε₁2, hr, hrh,
    hinj, hder, fun p hp hpb => ?_, fun q hq => ?_, fun t ht => ?_⟩
  · have hpC : p ∉ C := fun h => hball (Metric.ball_subset_ball hrr₀ hpb) ⟨p, h, rfl⟩
    rcases hp with hp | hp
    · obtain ⟨i', t', ht', rfl⟩ := mem_iUnion.1 hp
      have hi' : i' = i := by
        by_contra hne
        refine hpC (Or.inl (Or.inl ?_))
        simp only [mem_iUnion, mem_image]
        exact ⟨i', hne, t', ht', rfl⟩
      subst hi'
      refine ⟨t', ?_, rfl⟩
      by_contra hnot
      refine hpC (Or.inl (Or.inr ⟨t', ⟨ht', fun hmem => hnot ?_⟩, rfl⟩))
      rw [Real.closedBall_eq_Icc]
      exact ⟨hmem.1.le, hmem.2.le⟩
    · exact absurd (Or.inr hp) hpC
  · have h1 : dist q.1 (T.arc i t₀).1 < r :=
      lt_of_le_of_lt (le_max_left _ _) (Metric.mem_ball.1 hq)
    rw [Real.dist_eq, abs_lt] at h1
    exact ⟨by linarith, by linarith⟩
  · exact hnear (Metric.mem_ball.2 (lt_of_le_of_lt (Metric.mem_closedBall.1 ht)
      ((min_le_left _ _).trans_lt (by linarith))))

/-- Changing an arc of a tangle in generic position near an end point.  If the linear coordinate
`g` of the plane of the diagram has nonzero derivative along the arc `i` at its end point of
parameter `t₀`, there are a radius `ε` of parameters and a disc of radius `r` round the projection
of the end point such that the tangle is joined, through tangles in generic position, to the
tangle with the arc `i` replaced by `T.arc i + B`, for every smooth `B` with vanishing coordinate
`g` that vanishes at `t₀` and at the parameters further than `ε` from `t₀`, as soon as the curves
`T.arc i + u • B`, `u ∈ [0, 1]`, stay over the disc and in the box for the parameters within `ε`
of `t₀`. -/
theorem exists_genericJoined_near_end {T : TangleB k l} (hT : T.HasGenericProjection)
    (i : Fin k) {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1) {g : ℝ × ℝ × ℝ →L[ℝ] ℝ}
    (hg : ∀ p q, proj p = proj q → g p = g q) (hgd : g (deriv (T.arc i) t₀) ≠ 0) :
    ∃ ε r : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ 0 < r ∧ r ≤ T.height ∧
      (∀ q ∈ Metric.ball (proj (T.arc i t₀)) r, 0 < q.1 ∧ q.1 < T.width) ∧
      (∀ t ∈ Metric.closedBall t₀ ε,
        proj (T.arc i t) ∈ Metric.ball (proj (T.arc i t₀)) (r / 2)) ∧
      ∀ B : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ B → (∀ t, t ∉ Metric.closedBall t₀ ε → B t = 0) →
        (∀ t, g (B t) = 0) → B t₀ = 0 →
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Metric.closedBall t₀ ε, t ∈ Icc (0 : ℝ) 1 →
          proj (T.arc i t + u • B t) ∈ Metric.ball (proj (T.arc i t₀)) r) →
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Metric.closedBall t₀ ε, t ∈ Ioo (0 : ℝ) 1 →
          T.arc i t + u • B t ∈ openBox T.width T.height) →
        ∃ T' : TangleB k l, T.GenericJoined T' ∧ (∀ t, T'.arc i t = T.arc i t + B t) ∧
          (∀ j, j ≠ i → T'.arc j = T.arc j) ∧ T'.arc i =ᶠ[𝓝 (1 - t₀)] T.arc i := by
  obtain ⟨ε₁, r, ε, hε, hεε₁, hε₁, hr, hrh, hinj, hder, honly, hqx, hnear⟩ :=
    exists_endChart T i ht₀ hgd
  refine ⟨ε, r, hε, by linarith, hr, hrh, hqx, hnear, fun B hB hout hgB hB0 hD hbox => ?_⟩
  have hfar : ∀ t, 1 / 2 < dist t t₀ → B t = 0 := fun t ht =>
    hout t fun h => by linarith [Metric.mem_closedBall.1 h]
  have h0 : B 0 = 0 := by
    rcases ht₀ with rfl | rfl
    · exact hB0
    · exact hfar 0 (by rw [Real.dist_eq]; norm_num)
  have h1 : B 1 = 0 := by
    rcases ht₀ with rfl | rfl
    · exact hfar 1 (by rw [Real.dist_eq]; norm_num)
    · exact hB0
  obtain ⟨T', hT', harc, hne⟩ := exists_genericJoined_add hT i hB hg Metric.isClosed_closedBall
    (Metric.closedBall_subset_closedBall hεε₁) hout hD honly hgB hinj hder hbox h0 h1
  refine ⟨T', hT', harc, hne, Metric.eventually_nhds_iff.2 ⟨1 / 2, by norm_num, fun t ht => ?_⟩⟩
  have hd : 1 / 2 < dist t t₀ := by
    rw [Real.dist_eq, abs_lt] at ht
    rw [Real.dist_eq, lt_abs]
    rcases ht₀ with rfl | rfl
    · left
      linarith
    · right
      linarith
  rw [harc, hfar t hd, add_zero]

/-! ### The two stages at one end point -/

/-- First stage.  An arc of a tangle in generic position that is tangent to the face of the box
at one of its end points is made transversal to the face there, by an isotopy of plane diagrams
that changes only this arc, and only near this end point. -/
theorem exists_genericJoined_transversal {T : TangleB k l} (hT : T.HasGenericProjection)
    (i : Fin k) {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1) (hz : (deriv (T.arc i) t₀).2.2 = 0) :
    ∃ T' : TangleB k l, T.GenericJoined T' ∧ (deriv (T'.arc i) t₀).2.2 ≠ 0 ∧
      (∀ j, j ≠ i → T'.arc j = T.arc j) ∧ T'.arc i =ᶠ[𝓝 (1 - t₀)] T.arc i := by
  have ht₀' : t₀ ∈ Icc (0 : ℝ) 1 := by rcases ht₀ with rfl | rfl <;> simp
  have hdiff : Differentiable ℝ (T.arc i) := (T.arc_contDiff i).differentiable (by simp)
  have he : T.arc i t₀ ∈ endLines T.width T.height := by
    rcases ht₀ with rfl | rfl
    · exact T.arc_zero_mem i
    · exact T.arc_one_mem i
  -- the projection is a graph over the `x`-axis near the end point
  have hx : (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (deriv (T.arc i) t₀) ≠ 0 := fun h =>
    hT.1 (T.arc i t₀, deriv (T.arc i) t₀) (Or.inl ⟨i, t₀, ht₀', rfl⟩) (Prod.ext h hz)
  obtain ⟨ε, r, hε, hε2, hr, hrh, -, hnear, H⟩ := exists_genericJoined_near_end hT i ht₀
    (g := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
    (fun p q h => (congrArg Prod.fst h : (proj p).1 = (proj q).1)) hx
  -- the change of the heights: a bump function times the distance to the end of the parameter
  -- interval, with the sign that points into the box
  let φ : ContDiffBump t₀ := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hφs : ContDiff ℝ ∞ φ := φ.contDiff
  obtain ⟨s, hs, hs0, hsh⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ((T.arc i t₀).2.2 = 0 → s = 1) ∧
      ((T.arc i t₀).2.2 = T.height → s = -1) := by
    by_cases h : (T.arc i t₀).2.2 = 0
    · exact ⟨1, Or.inl rfl, fun _ => rfl, fun h' => absurd (h.symm.trans h') T.height_pos.ne⟩
    · exact ⟨-1, Or.inr rfl, fun h' => absurd h' h, fun _ => rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ → ℝ, ∀ t, m t = (1 - 2 * t₀) * (t - t₀) := ⟨_, fun _ => rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ → ℝ × ℝ × ℝ, ∀ t, B t = (0, 0, s * (r / 2) * (φ t * m t)) :=
    ⟨_, fun _ => rfl⟩
  have hms : ContDiff ℝ ∞ m := by
    rw [show m = fun t => (1 - 2 * t₀) * (t - t₀) from funext hm]
    exact contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hBs : ContDiff ℝ ∞ B := by
    rw [show B = fun t => (0, 0, s * (r / 2) * (φ t * m t)) from funext hBdef]
    exact contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.mul (hφs.mul hms)))
  have hpt : ∀ u t, T.arc i t + u • B t =
      ((T.arc i t).1, (T.arc i t).2.1, (T.arc i t).2.2 + s * (r / 2) * (u * (φ t * m t))) := by
    intro u t
    rw [hBdef]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      ring
  -- the size and the sign of the change
  have hmb : ∀ t ∈ Metric.closedBall t₀ ε, t ∈ Icc (0 : ℝ) 1 → 0 ≤ m t ∧ m t ≤ ε := by
    intro t ht ht01
    rw [Real.closedBall_eq_Icc] at ht
    rw [hm]
    rcases ht₀ with rfl | rfl
    · constructor <;> linarith [ht.1, ht.2, ht01.1]
    · constructor <;> linarith [ht.1, ht.2, ht01.2]
  have hδ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Metric.closedBall t₀ ε, t ∈ Icc (0 : ℝ) 1 →
      |s * (r / 2) * (u * (φ t * m t))| ≤ r / 4 ∧ 0 ≤ s * (s * (r / 2) * (u * (φ t * m t))) := by
    intro u hu t ht ht01
    obtain ⟨m0, m1⟩ := hmb t ht ht01
    have w0 : 0 ≤ u * (φ t * m t) := mul_nonneg hu.1 (mul_nonneg φ.nonneg m0)
    have w1 : u * (φ t * m t) ≤ 1 * (1 * ε) :=
      mul_le_mul hu.2 (mul_le_mul φ.le_one m1 m0 zero_le_one) (mul_nonneg φ.nonneg m0)
        zero_le_one
    rcases hs with rfl | rfl
    · rw [abs_of_nonneg (by positivity)]
      constructor <;> nlinarith
    · rw [show -1 * (r / 2) * (u * (φ t * m t)) = -((r / 2) * (u * (φ t * m t))) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
      constructor <;> nlinarith
  have hzb : ∀ t ∈ Metric.closedBall t₀ ε,
      dist (T.arc i t).1 (T.arc i t₀).1 < r / 2 ∧ |(T.arc i t).2.2 - (T.arc i t₀).2.2| < r / 2 :=
    fun t ht => by
      have h := Metric.mem_ball.1 (hnear t ht)
      rw [Prod.dist_eq] at h
      exact ⟨lt_of_le_of_lt (le_max_left _ _) h, by
        rw [← Real.dist_eq]
        exact lt_of_le_of_lt (le_max_right _ _) h⟩
  have hD : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Metric.closedBall t₀ ε, t ∈ Icc (0 : ℝ) 1 →
      proj (T.arc i t + u • B t) ∈ Metric.ball (proj (T.arc i t₀)) r := by
    intro u hu t ht ht01
    obtain ⟨z1, z2⟩ := hzb t ht
    obtain ⟨d1, -⟩ := hδ u hu t ht ht01
    rw [hpt, Metric.mem_ball, Prod.dist_eq]
    refine max_lt (z1.trans (half_lt_self hr)) ?_
    show dist ((T.arc i t).2.2 + s * (r / 2) * (u * (φ t * m t))) (T.arc i t₀).2.2 < r
    rw [Real.dist_eq, abs_lt]
    rw [abs_lt] at z2
    rw [abs_le] at d1
    constructor <;> linarith [d1.1, d1.2, z2.1, z2.2]
  have hbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Metric.closedBall t₀ ε, t ∈ Ioo (0 : ℝ) 1 →
      T.arc i t + u • B t ∈ openBox T.width T.height := by
    intro u hu t ht ht01
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := T.arc_mem_openBox i t ht01
    obtain ⟨-, z2⟩ := hzb t ht
    obtain ⟨d1, d2⟩ := hδ u hu t ht (Ioo_subset_Icc_self ht01)
    rw [abs_lt] at z2
    rw [abs_le] at d1
    rw [hpt]
    refine ⟨b1, b2, b3, b4, ?_, ?_⟩
    · show 0 < (T.arc i t).2.2 + s * (r / 2) * (u * (φ t * m t))
      rcases he.2.2.2 with h0 | h0
      · have hs1 := hs0 h0
        subst hs1
        linarith
      · rw [h0] at z2
        linarith [d1.1, z2.1]
    · show (T.arc i t).2.2 + s * (r / 2) * (u * (φ t * m t)) < T.height
      rcases he.2.2.2 with h0 | h0
      · rw [h0] at z2
        linarith [d1.2, z2.2]
      · have hs1 := hsh h0
        subst hs1
        linarith
  obtain ⟨T', hT', harc, hne, hev⟩ := H B hBs
    (fun t ht => by
      rw [hBdef, φ.zero_of_le_dist (not_le.1 fun h => ht (Metric.mem_closedBall.2 h)).le,
        zero_mul, mul_zero]
      rfl)
    (fun t => by rw [hBdef]; rfl)
    (by rw [hBdef, hm, sub_self, mul_zero, mul_zero, mul_zero]; rfl) hD hbox
  refine ⟨T', hT', ?_, hne, hev⟩
  -- the new arc is transversal to the face
  have hφd : HasDerivAt φ (deriv φ t₀) t₀ := ((hφs.differentiable (by simp)) t₀).hasDerivAt
  have hmd : HasDerivAt m (1 - 2 * t₀) t₀ := by
    rw [show m = fun t => (1 - 2 * t₀) * (t - t₀) from funext hm]
    simpa using ((hasDerivAt_id t₀).sub_const t₀).const_mul (1 - 2 * t₀)
  have hBd : HasDerivAt (fun t => s * (r / 2) * (φ t * m t))
      (s * (r / 2) * (deriv φ t₀ * m t₀ + φ t₀ * (1 - 2 * t₀))) t₀ :=
    (hφd.mul hmd).const_mul _
  have hT'd : HasDerivAt (T'.arc i) (deriv (T.arc i) t₀ +
      (0, 0, s * (r / 2) * (deriv φ t₀ * m t₀ + φ t₀ * (1 - 2 * t₀)))) t₀ := by
    rw [show T'.arc i = fun t => T.arc i t + (0, 0, s * (r / 2) * (φ t * m t)) from
      funext fun t => by rw [harc, hBdef]]
    exact (hdiff t₀).hasDerivAt.add
      ((hasDerivAt_const t₀ (0 : ℝ)).prodMk ((hasDerivAt_const t₀ (0 : ℝ)).prodMk hBd))
  rw [hT'd.deriv]
  show (deriv (T.arc i) t₀).2.2 + s * (r / 2) * (deriv φ t₀ * m t₀ + φ t₀ * (1 - 2 * t₀)) ≠ 0
  rw [hz, hm, sub_self, mul_zero, mul_zero, zero_add, zero_add,
    φ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hε).le), one_mul]
  have hs' : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have h12 : 1 - 2 * t₀ ≠ 0 := by rcases ht₀ with rfl | rfl <;> norm_num
  exact mul_ne_zero (mul_ne_zero hs' (half_pos hr).ne') h12

/-- Second stage.  An arc of a tangle in generic position that is transversal to the face of the
box at one of its end points is made vertical near this end point, by an isotopy of plane
diagrams that changes only this arc, and only near this end point. -/
theorem exists_genericJoined_vertical {T : TangleB k l} (hT : T.HasGenericProjection)
    (i : Fin k) {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1) (hz : (deriv (T.arc i) t₀).2.2 ≠ 0) :
    ∃ T' : TangleB k l, T.GenericJoined T' ∧
      (∀ᶠ t in 𝓝 t₀, (deriv (T'.arc i) t).1 = 0 ∧ (deriv (T'.arc i) t).2.1 = 0) ∧
      (∀ j, j ≠ i → T'.arc j = T.arc j) ∧ T'.arc i =ᶠ[𝓝 (1 - t₀)] T.arc i := by
  have hdiff : Differentiable ℝ (T.arc i) := (T.arc_contDiff i).differentiable (by simp)
  have he : T.arc i t₀ ∈ endLines T.width T.height := by
    rcases ht₀ with rfl | rfl
    · exact T.arc_zero_mem i
    · exact T.arc_one_mem i
  -- the projection is a graph over the `z`-axis near the end point
  obtain ⟨ε, r, hε, hε2, hr, hrh, hqx, hnear, H⟩ := exists_genericJoined_near_end hT i ht₀
    (g := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
    (fun p q h => (congrArg Prod.snd h : (proj p).2 = (proj q).2)) hz
  -- the coordinates `x - x₀` and `y` are scaled down to zero near the end point
  let φ : ContDiffBump t₀ := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hφs : ContDiff ℝ ∞ φ := φ.contDiff
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ → ℝ × ℝ × ℝ, ∀ t, B t =
      (-(φ t * ((T.arc i t).1 - (T.arc i t₀).1)), -(φ t * (T.arc i t).2.1), 0) :=
    ⟨_, fun _ => rfl⟩
  have hBs : ContDiff ℝ ∞ B := by
    rw [show B = fun t => (-(φ t * ((T.arc i t).1 - (T.arc i t₀).1)),
      -(φ t * (T.arc i t).2.1), (0 : ℝ)) from funext hBdef]
    have hx : ContDiff ℝ ∞ fun t => (T.arc i t).1 := contDiff_fst.comp (T.arc_contDiff i)
    have hy : ContDiff ℝ ∞ fun t => (T.arc i t).2.1 :=
      contDiff_fst.comp (contDiff_snd.comp (T.arc_contDiff i))
    exact ((hφs.mul (hx.sub contDiff_const)).neg).prodMk
      (((hφs.mul hy).neg).prodMk contDiff_const)
  have hpt : ∀ u t, T.arc i t + u • B t =
      ((T.arc i t₀).1 + (1 - u * φ t) * ((T.arc i t).1 - (T.arc i t₀).1),
        (1 - u * φ t) * (T.arc i t).2.1, (T.arc i t).2.2) := by
    intro u t
    rw [hBdef]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      ring
    · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
      ring
    · simp
  have hθ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 ≤ 1 - u * φ t ∧ 1 - u * φ t ≤ 1 := by
    intro u hu t
    have h1 : 0 ≤ φ t := φ.nonneg
    have h2 : φ t ≤ 1 := φ.le_one
    exact ⟨by nlinarith [mul_le_one₀ hu.2 h1 h2], by nlinarith [mul_nonneg hu.1 h1]⟩
  have hD : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Metric.closedBall t₀ ε, t ∈ Icc (0 : ℝ) 1 →
      proj (T.arc i t + u • B t) ∈ Metric.ball (proj (T.arc i t₀)) r := by
    intro u hu t ht _
    have h := Metric.mem_ball.1 (hnear t ht)
    rw [Prod.dist_eq] at h
    have h1 : dist (T.arc i t).1 (T.arc i t₀).1 < r / 2 := lt_of_le_of_lt (le_max_left _ _) h
    have h2 : dist (T.arc i t).2.2 (T.arc i t₀).2.2 < r / 2 :=
      lt_of_le_of_lt (le_max_right _ _) h
    obtain ⟨θ0, θ1⟩ := hθ u hu t
    rw [hpt, Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ (h2.trans (half_lt_self hr))
    show dist ((T.arc i t₀).1 + (1 - u * φ t) * ((T.arc i t).1 - (T.arc i t₀).1))
      (T.arc i t₀).1 < r
    rw [Real.dist_eq] at h1 ⊢
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg θ0]
    have := mul_le_mul_of_nonneg_right θ1 (abs_nonneg ((T.arc i t).1 - (T.arc i t₀).1))
    linarith
  have hbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Metric.closedBall t₀ ε, t ∈ Ioo (0 : ℝ) 1 →
      T.arc i t + u • B t ∈ openBox T.width T.height := by
    intro u hu t ht ht01
    have hq := hqx _ (hD u hu t ht (Ioo_subset_Icc_self ht01))
    obtain ⟨-, -, b3, b4, b5, b6⟩ := T.arc_mem_openBox i t ht01
    obtain ⟨θ0, θ1⟩ := hθ u hu t
    rw [hpt] at hq ⊢
    have hy : |(1 - u * φ t) * (T.arc i t).2.1| < 1 := by
      rw [abs_mul, abs_of_nonneg θ0]
      have h1 := mul_le_mul_of_nonneg_right θ1 (abs_nonneg (T.arc i t).2.1)
      have h2 : |(T.arc i t).2.1| < 1 := abs_lt.2 ⟨b3, b4⟩
      linarith
    exact ⟨hq.1, hq.2, (abs_lt.1 hy).1, (abs_lt.1 hy).2, b5, b6⟩
  obtain ⟨T', hT', harc, hne, hev⟩ := H B hBs
    (fun t ht => by
      rw [hBdef, φ.zero_of_le_dist (not_le.1 fun h => ht (Metric.mem_closedBall.2 h)).le,
        zero_mul, zero_mul, neg_zero]
      rfl)
    (fun t => by rw [hBdef]; rfl)
    (by rw [hBdef, sub_self, mul_zero, he.2.2.1, mul_zero, neg_zero]; rfl) hD hbox
  refine ⟨T', hT', ?_, hne, hev⟩
  -- near the end point the new arc runs along the vertical line through the end point
  have hvert : ∀ᶠ t in 𝓝 t₀, T'.arc i t = ((T.arc i t₀).1, 0, (T.arc i t).2.2) := by
    refine Metric.eventually_nhds_iff.2 ⟨ε / 2, half_pos hε, fun t ht => ?_⟩
    have h1 : φ t = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall.2 ht.le)
    have h2 := hpt 1 t
    rw [one_smul, one_mul, h1, sub_self, zero_mul, zero_mul, add_zero] at h2
    rw [harc, h2]
  filter_upwards [hvert.eventually_nhds] with t ht
  have hd : HasDerivAt (T'.arc i) (0, 0, (deriv (T.arc i) t).2.2) t := by
    have h1 : HasDerivAt (fun t => ((T.arc i t₀).1, (0 : ℝ), (T.arc i t).2.2))
        (0, 0, (deriv (T.arc i) t).2.2) t :=
      (hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk (hdiff t).hasDerivAt.snd.snd)
    exact h1.congr_of_eventuallyEq ht
  rw [hd.deriv]
  exact ⟨rfl, rfl⟩

/-- An arc of a tangle in generic position is made vertical near one of its end points, by an
isotopy of plane diagrams that changes only this arc, and only near this end point. -/
theorem exists_genericJoined_vertical_end {T : TangleB k l} (hT : T.HasGenericProjection)
    (i : Fin k) {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1) :
    ∃ T' : TangleB k l, T.GenericJoined T' ∧
      (∀ᶠ t in 𝓝 t₀, (deriv (T'.arc i) t).1 = 0 ∧ (deriv (T'.arc i) t).2.1 = 0) ∧
      (∀ j, j ≠ i → T'.arc j = T.arc j) ∧ T'.arc i =ᶠ[𝓝 (1 - t₀)] T.arc i := by
  by_cases hz : (deriv (T.arc i) t₀).2.2 = 0
  · obtain ⟨T₁, h₁, hz₁, hne₁, hev₁⟩ := exists_genericJoined_transversal hT i ht₀ hz
    obtain ⟨T₂, h₂, hv, hne₂, hev₂⟩ :=
      exists_genericJoined_vertical h₁.hasGenericProjection i ht₀ hz₁
    exact ⟨T₂, h₁.trans h₂, hv, fun j hj => (hne₂ j hj).trans (hne₁ j hj), hev₂.trans hev₁⟩
  · exact exists_genericJoined_vertical hT i ht₀ hz

/-! ### All end points -/

/-- The arcs of a tangle in generic position are made vertical near any given set of their end
points by an isotopy of plane diagrams; the end point `(i, false)` is the initial point of the arc
`i` and `(i, true)` its final point. -/
theorem exists_genericJoined_vertical_ends {T : TangleB k l} (hT : T.HasGenericProjection)
    (S : Finset (Fin k × Bool)) :
    ∃ T' : TangleB k l, T.GenericJoined T' ∧ ∀ e ∈ S, ∀ᶠ t in 𝓝 (if e.2 then (1 : ℝ) else 0),
      (deriv (T'.arc e.1) t).1 = 0 ∧ (deriv (T'.arc e.1) t).2.1 = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨T, GenericJoined.refl hT, fun e he => absurd he (Finset.notMem_empty e)⟩
  | insert e S _ ih =>
    obtain ⟨T₁, h₁, hv₁⟩ := ih
    have ht₀ : (if e.2 then (1 : ℝ) else 0) = 0 ∨ (if e.2 then (1 : ℝ) else 0) = 1 := by
      cases e.2 <;> simp
    obtain ⟨T₂, h₂, hv, hne, hev⟩ :=
      exists_genericJoined_vertical_end h₁.hasGenericProjection e.1 ht₀
    refine ⟨T₂, h₁.trans h₂, fun e' he' => ?_⟩
    rcases Finset.mem_insert.1 he' with rfl | he'
    · exact hv
    · by_cases h1 : e'.1 = e.1
      · by_cases h2 : e'.2 = e.2
        · rw [Prod.ext h1 h2]
          exact hv
        · -- the other end point of the same arc
          have h3 : (if e'.2 then (1 : ℝ) else 0) = 1 - (if e.2 then (1 : ℝ) else 0) := by
            cases h : e'.2 <;> cases h' : e.2 <;> simp_all
          have h4 := hv₁ e' he'
          rw [h3, h1] at h4 ⊢
          filter_upwards [hev.deriv, h4] with t e1 e2
          rw [e1]
          exact e2
      · rw [hne _ h1]
        exact hv₁ e' he'

/-- **Vertical ends.**  A tangle in generic position is carried, by an isotopy of plane diagrams
that keeps track of the parametrisations, to a tangle whose arcs are vertical near their end
points. -/
theorem HasGenericProjection.exists_genericJoined_hasVerticalEnds {T : TangleB k l}
    (hT : T.HasGenericProjection) :
    ∃ T' : TangleB k l, T.GenericJoined T' ∧ T'.HasVerticalEnds := by
  obtain ⟨T', h, hv⟩ := exists_genericJoined_vertical_ends hT Finset.univ
  refine ⟨T', h, fun i => ?_⟩
  obtain ⟨ε₀, hε₀, h0⟩ := Metric.eventually_nhds_iff.1 (hv (i, false) (Finset.mem_univ _))
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.eventually_nhds_iff.1 (hv (i, true) (Finset.mem_univ _))
  have hm0 : min ε₀ ε₁ / 2 < ε₀ := by linarith [min_le_left ε₀ ε₁]
  have hm1 : min ε₀ ε₁ / 2 < ε₁ := by linarith [min_le_right ε₀ ε₁]
  refine ⟨min ε₀ ε₁ / 2, half_pos (lt_min hε₀ hε₁), fun t ht => ?_⟩
  rcases ht with ht | ht
  · refine h0 ?_
    simp only [Bool.false_eq_true, if_false, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · refine h1 ?_
    simp only [if_true, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

end TangleB
