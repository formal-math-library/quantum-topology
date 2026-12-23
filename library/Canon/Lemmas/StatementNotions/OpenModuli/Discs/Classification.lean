/-
The classification of simply connected surfaces with open boundaries.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.EndComponents
import Canon.Lemmas.StatementNotions.OpenModuli.ComplexFamilies
import Canon.Lemmas.StatementNotions.OpenModuli.ComplexMaps
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Next
import Canon.Lemmas.StatementNotions.OpenModuli.Pullback

/-!
# Simply connected surfaces with open boundaries

Thick surfaces whose components are simply connected are classified by the order of the open
boundaries along the free boundary and by the branes of the components without open boundaries.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.endsAt`: the open boundaries of a component.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsThick.exists_isSmoothIso_of_components`: the
  classification.
* `StatementNotions.OpenModuli.SurfaceFamily.IsThick.exists_isSmoothIso`: connected surfaces with open
  boundaries.
-/

open ChainFactorization Set Filter Function Topology TopologicalSpace Manifold OpenClosedTFT
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ} {X : SurfaceFamily α β n}
  {b : ExtendedSimplex n}

/-- The wider ends of a thick surface preserve the orientation of its complex structure. -/
theorem IsThick.exists_isEnds (h : X.IsThick) {o : Manifold.Orientation (𝓡∂ 2) X.carrier}
    (ho : IsComplexOrientation o (X.J b)) : ∃ R e, 8 < R ∧ IsEnds R o e ∧
      ∀ k z, 1 < ‖z.1‖ → ‖z.1‖ < 8 → X.ends b k z = e k z := by
  obtain ⟨R, o', e, hR, he, h⟩ := h
  have hn : Continuous fun z : EuclideanHalfSpace 2 => ‖z.1‖ := continuous_subtype_val.norm
  have h1 : ∀ k z, 1 < ‖z.1‖ → ‖z.1‖ < 8 → planeOrientation.PreservesAt o (e k) z :=
    fun k z hz hz' => (preservesAt_ends ho k hz hz').congr_of_eventuallyEq (by
      filter_upwards [hn.continuousAt.eventually_const_lt hz,
        hn.continuousAt.eventually_lt_const hz'] with w hw hw'
      exact h b k w hw hw')
  refine ⟨R, e, hR, ⟨he.1, fun k z hz hz' => ?_, he.3, he.4, he.5⟩, h b⟩
  rcases lt_or_ge ‖z.1‖ 8 with hz8 | hz8
  · exact h1 k z hz hz8
  let f : ℝ → EuclideanHalfSpace 2 := fun t => ⟨|t| • z.1, mul_nonneg (abs_nonneg t) z.2⟩
  have hf : Continuous f := (continuous_abs.smul continuous_const).subtype_mk _
  have hf' : ∀ t, ‖(f t).1‖ = |t| * ‖z.1‖ := fun t => by
    rw [norm_smul, Real.norm_eq_abs, abs_abs]
  have h0 : 0 < ‖z.1‖ := one_pos.trans hz
  have h2 : 2 / ‖z.1‖ ≤ 1 := (div_le_one h0).2 (by linarith)
  have h3 : ‖(f (2 / ‖z.1‖)).1‖ = 2 := by
    rw [hf', abs_of_pos (by positivity), div_mul_cancel₀ _ h0.ne']
  have h4 : f 1 = z := Subtype.ext (by simp [f])
  refine (h1 k (f (2 / ‖z.1‖)) (by rw [h3]; norm_num)
    (by rw [h3]; norm_num)).of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      (isPreconnected_Icc.image f hf.continuousOn) (U := f '' Icc (2 / ‖z.1‖) 1) ?_
      ⟨_, ⟨le_rfl, h2⟩, rfl⟩ ⟨1, ⟨h2, le_rfl⟩, h4⟩
  rintro _ ⟨t, ht, rfl⟩
  have ht0 : 0 < t := (by positivity : 0 < 2 / ‖z.1‖).trans_le ht.1
  have h5 := (div_le_iff₀ h0).1 ht.1
  refine he.isLocalDiffeomorphAt k _ ?_ ?_ <;> rw [hf', abs_of_pos ht0]
  · linarith
  · nlinarith [ht.2]

/-- The sides of an open boundary in terms of wider ends. -/
theorem mk_wide_edgePoint {R u : ℝ} {o : Manifold.Orientation (𝓡∂ 2) X.carrier}
    {e : Fin α.numOpen ⊕ Fin β.numOpen → EuclideanHalfSpace 2 → X.carrier} (hR : 8 < R)
    (he : IsEnds R o e) (h : ∀ k z, 1 < ‖z.1‖ → ‖z.1‖ < 8 → X.ends b k z = e k z)
    (k : Fin α.numOpen ⊕ Fin β.numOpen) {x : (𝓡∂ 2).boundary X.carrier} (hu : |u| = 8)
    (hx : e k (edgePoint u) = x) :
    ConnectedComponents.mk x = X.side k (if 0 < u then k.isLeft else k.isRight) := by
  have h1 : ∀ w ∈ uIcc (u / 4) u, 2 ≤ |w| ∧ |w| ≤ 8 ∧ (0 < w ↔ 0 < u) := fun w hw => by
    rcases eq_or_eq_neg_of_abs_eq hu with rfl | rfl
    · rw [uIcc_of_le (by norm_num)] at hw
      have hw0 : 0 < w := by linarith [hw.1]
      rw [abs_of_pos hw0]
      exact ⟨by linarith [hw.1], hw.2, by simp [hw0]⟩
    · rw [uIcc_of_ge (by norm_num)] at hw
      have hw0 : w < 0 := by linarith [hw.2]
      rw [abs_of_neg hw0]
      exact ⟨by linarith [hw.2], by linarith [hw.1], iff_of_false hw0.not_gt (by norm_num)⟩
  have h2 := h1 _ left_mem_uIcc
  have h3 : |u / 4| < 8 := by rw [abs_div, hu]; norm_num
  have h4 := he.edge_mem_boundary k (by linarith) (h3.trans hR)
  rw [← he.mk_edge_eq_mk_edge k (x := ⟨_, h4⟩) rfl hx fun w hw => by
    constructor <;> linarith [(h1 w hw).1, (h1 w hw).2.1], ← if_congr h2.2.2 rfl rfl]
  refine mk_ends_edgePoint (b := b) (by linarith) h3 (h k _ ?_ ?_)
  · rw [norm_edgePoint]
    linarith
  · rwa [norm_edgePoint]

/-- The open boundaries of the component of a point. -/
def endsAt (X : SurfaceFamily α β n) (x : X.carrier) : Set (Fin α.numOpen ⊕ Fin β.numOpen) :=
  {e | ∃ b, ∃ z ∈ halfAnnulus, X.ends b e z ∈ connectedComponent x}

/-- A component has an open boundary exactly if it contains a point of a wider end. -/
theorem nonempty_endsAt_iff {X : SurfaceFamily α β 0} {b : ExtendedSimplex 0} {R : ℝ}
    {o : Manifold.Orientation (𝓡∂ 2) X.carrier}
    {e : Fin α.numOpen ⊕ Fin β.numOpen → EuclideanHalfSpace 2 → X.carrier} (hR : 8 < R)
    (he : IsEnds R o e) (h : ∀ k z, 1 < ‖z.1‖ → ‖z.1‖ < 8 → X.ends b k z = e k z) {x : X.carrier} :
    (X.endsAt x).Nonempty ↔ ∃ i, e i (edgePoint 8) ∈ connectedComponent x := by
  have : LocallyConnectedSpace X.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) X.carrier
  have h8 : ‖(edgePoint 8).1‖ = 8 := (norm_edgePoint 8).trans (by norm_num)
  constructor
  · rintro ⟨i, b', z, hz, hi⟩
    obtain rfl := Subsingleton.elim b b'
    rw [h i z hz.1 hz.2] at hi
    exact ⟨i, he.mem_of_mem isClopen_connectedComponent i hz.1 (hz.2.trans hR)
      (by rw [h8]; norm_num) (h8.trans_lt hR) hi⟩
  · rintro ⟨i, hi⟩
    have hz := (middlePoint 0).2
    refine ⟨i, b, middlePoint 0, hz, ?_⟩
    rw [h i _ hz.1 hz.2]
    exact he.mem_of_mem isClopen_connectedComponent i (by rw [h8]; norm_num) (h8.trans_lt hR)
      hz.1 (hz.2.trans hR) hi

/-- The label is constant on a simply connected component without open boundaries. -/
theorem label_eq_of_endsAt_eq_empty {X : SurfaceFamily α β 0} {x y : (𝓡∂ 2).boundary X.carrier}
    (hX : SimplyConnectedSpace (connectedComponent x.1)) (hx : X.endsAt x = ∅)
    (hy : y.1 ∈ connectedComponent x.1) : X.label y = X.label x := by
  have b : ExtendedSimplex 0 := Classical.arbitrary _
  obtain ⟨o, ho⟩ := X.exists_isComplexOrientation b
  have h := (isEnds ho).mem_connectedComponentIn_of_component (by norm_num) x.2 y.2 hX
    (fun i z hz hz' hi => hx.le ⟨b, z, ⟨hz, hz'.trans (by norm_num)⟩, hi⟩) hy
  exact X.isLocallyConstant_label.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (ConnectedComponents.coe_eq_coe'.1 (mem_connectedComponentIn_iff.1 h).symm)
    mem_connectedComponent

/-- A point lies in the component of exactly one cycle of open boundaries or in exactly one
component without open boundaries. -/
theorem existsUnique_mem_component {X : SurfaceFamily α β 0} {b : ExtendedSimplex 0} {R : ℝ}
    {o : Manifold.Orientation (𝓡∂ 2) X.carrier}
    {e : Fin α.numOpen ⊕ Fin β.numOpen → EuclideanHalfSpace 2 → X.carrier} (hR : 8 < R)
    (he : IsEnds R o e) (h : ∀ k z, 1 < ‖z.1‖ → ‖z.1‖ < 8 → X.ends b k z = e k z)
    {τ : Equiv.Perm (Fin α.numOpen ⊕ Fin β.numOpen)} (hτ : ∀ i k, τ i = k ↔ e k (edgePoint 8) ∈
      connectedComponentIn ((𝓡∂ 2).boundary X.carrier) (e i (edgePoint (-8))))
    (hX : ∀ x : X.carrier, SimplyConnectedSpace (connectedComponent x)) {κ : Type*}
    {p : κ → X.carrier} (hp : ∀ k l, p l ∈ connectedComponent (p k) → k = l)
    (hp' : ∀ x, X.endsAt x = ∅ ↔ ∃ k, x ∈ connectedComponent (p k)) (x : X.carrier) :
    ∃! j : Quotient (Equiv.Perm.SameCycle.setoid τ) ⊕ κ,
      x ∈ connectedComponent (Sum.elim (fun a => e a.out (edgePoint 8)) p j) := by
  have h0 : ∀ i, x ∈ connectedComponent (e i (edgePoint 8)) → (X.endsAt x).Nonempty := fun i hi =>
    (nonempty_endsAt_iff hR he h).2 ⟨i, (connectedComponent_eq hi).le mem_connectedComponent⟩
  rcases (X.endsAt x).eq_empty_or_nonempty with hx | hx
  · obtain ⟨k, hk⟩ := (hp' x).1 hx
    refine ⟨.inr k, hk, ?_⟩
    rintro (a | l) hl
    · exact absurd hx (h0 _ hl).ne_empty
    · exact congrArg _ (hp l k ((connectedComponent_eq hl).ge ((connectedComponent_eq hk).le
        mem_connectedComponent)))
  · obtain ⟨a, ha, hu⟩ := he.existsUnique_mem_connectedComponent (by norm_num) hR hτ hX
      ((nonempty_endsAt_iff hR he h).1 hx)
    refine ⟨.inl a, ha, ?_⟩
    rintro (a' | l) hl
    · exact congrArg _ (hu a' hl)
    · exact absurd ((hp' x).2 ⟨l, hl⟩) hx.ne_empty

/-- **The classification**: thick surfaces with simply connected components are smoothly isomorphic
if the open boundaries follow each other in the same order along the free boundary and the
components without open boundaries correspond to each other, with the same branes. -/
theorem IsThick.exists_isSmoothIso_of_components {X Y : SurfaceFamily α β 0} (hX : X.IsThick)
    (hY : Y.IsThick) (hXc : ∀ x : X.carrier, SimplyConnectedSpace (connectedComponent x))
    (hYc : ∀ x : Y.carrier, SimplyConnectedSpace (connectedComponent x)) (h : X.next = Y.next)
    {κ : Type*} {p : κ → (𝓡∂ 2).boundary X.carrier} {q : κ → (𝓡∂ 2).boundary Y.carrier}
    (hp : ∀ k l, (p l).1 ∈ connectedComponent (p k).1 → k = l)
    (hp' : ∀ x, X.endsAt x = ∅ ↔ ∃ k, x ∈ connectedComponent (p k).1)
    (hq : ∀ k l, (q l).1 ∈ connectedComponent (q k).1 → k = l)
    (hq' : ∀ x, Y.endsAt x = ∅ ↔ ∃ k, x ∈ connectedComponent (q k).1)
    (hpq : ∀ k, X.label (p k) = Y.label (q k)) :
    ∃ φ, IsSmoothIso X Y φ ∧
      ∀ b k, ∀ x ∈ connectedComponent (p k).1, φ b x ∈ connectedComponent (q k).1 := by
  have : LocallyConnectedSpace X.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) X.carrier
  have : LocallyConnectedSpace Y.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) Y.carrier
  have b : ExtendedSimplex 0 := Classical.arbitrary _
  obtain ⟨o, ho⟩ := X.exists_isComplexOrientation b
  obtain ⟨o', ho'⟩ := Y.exists_isComplexOrientation b
  obtain ⟨R, e, hR, he, hXe⟩ := hX.exists_isEnds ho
  obtain ⟨R', e', hR', he', hYe⟩ := hY.exists_isEnds ho'
  have h8 : (1 : ℝ) < 8 := by norm_num
  have h1 : |(-8 : ℝ)| = 8 := by norm_num
  have h2 : |(8 : ℝ)| = 8 := by norm_num
  have hb : ∀ k u, |u| = 8 → e k (edgePoint u) ∈ (𝓡∂ 2).boundary X.carrier := fun k u hu =>
    he.edge_mem_boundary k (hu ▸ h8) (hu ▸ hR)
  have hb' : ∀ k u, |u| = 8 → e' k (edgePoint u) ∈ (𝓡∂ 2).boundary Y.carrier := fun k u hu =>
    he'.edge_mem_boundary k (hu ▸ h8) (hu ▸ hR')
  have hτ : ∀ i k, X.next i = k ↔ e k (edgePoint 8) ∈
      connectedComponentIn ((𝓡∂ 2).boundary X.carrier) (e i (edgePoint (-8))) := fun i k => by
    rw [mem_connectedComponentIn_iff (x := ⟨_, hb i _ h1⟩) (y := ⟨_, hb k _ h2⟩),
      mk_wide_edgePoint hR he hXe i h1 rfl, mk_wide_edgePoint hR he hXe k h2 rfl,
      if_neg (by norm_num), if_pos (by norm_num), ← next_eq_iff]
  have hτ' : ∀ i k, X.next i = k ↔ e' k (edgePoint 8) ∈
      connectedComponentIn ((𝓡∂ 2).boundary Y.carrier) (e' i (edgePoint (-8))) := fun i k => by
    rw [mem_connectedComponentIn_iff (x := ⟨_, hb' i _ h1⟩) (y := ⟨_, hb' k _ h2⟩),
      mk_wide_edgePoint hR' he' hYe i h1 rfl, mk_wide_edgePoint hR' he' hYe k h2 rfl,
      if_neg (by norm_num), if_pos (by norm_num), ← next_eq_iff, h]
  let V := fun j : Quotient (Equiv.Perm.SameCycle.setoid X.next) ⊕ κ =>
    (⟨connectedComponent (Sum.elim (fun a => e a.out (edgePoint 8)) (fun k => (p k).1) j),
      isOpen_connectedComponent⟩ : Opens X.carrier)
  let V' := fun j : Quotient (Equiv.Perm.SameCycle.setoid X.next) ⊕ κ =>
    (⟨connectedComponent (Sum.elim (fun a => e' a.out (edgePoint 8)) (fun k => (q k).1) j),
      isOpen_connectedComponent⟩ : Opens Y.carrier)
  have hV := existsUnique_mem_component hR he hXe hτ hXc hp hp'
  have hV' := existsUnique_mem_component hR' he' hYe hτ' hYc hq hq'
  obtain ⟨Φ, hΦ, hΦV, hΦe⟩ := he.exists_diffeomorph_of_components he' h8 hR hR'
    (fun i k hik => (hτ' i k).1 ((hτ i k).2 hik)) (V := V) (V' := V') hV hV'
    (fun j => ⟨hXc _, by
      rcases j with a | k
      · exact ⟨⟨_, mem_connectedComponent⟩, ModelWithCorners.boundary_open.ge (hb _ _ h2)⟩
      · exact ⟨⟨_, mem_connectedComponent⟩, ModelWithCorners.boundary_open.ge (p k).2⟩⟩)
    (fun j => ⟨hYc _, by
      rcases j with a | k
      · exact ⟨⟨_, mem_connectedComponent⟩, ModelWithCorners.boundary_open.ge (hb' _ _ h2)⟩
      · exact ⟨⟨_, mem_connectedComponent⟩, ModelWithCorners.boundary_open.ge (q k).2⟩⟩)
    fun i j => by
      rcases j with a | k
      · exact (he.mem_connectedComponent_iff h8 hR hτ hXc).trans
          (he'.mem_connectedComponent_iff h8 hR' hτ' hYc).symm
      · refine iff_of_false (fun hi => ?_) fun hi => ?_
        · exact ((nonempty_endsAt_iff hR he hXe).2 ⟨i, hi⟩).ne_empty
            ((hp' _).2 ⟨k, mem_connectedComponent⟩)
        · exact ((nonempty_endsAt_iff hR' he' hYe).2 ⟨i, hi⟩).ne_empty
            ((hq' _).2 ⟨k, mem_connectedComponent⟩)
  have hφ : IsEmbeddingFamily fun _ : ExtendedSimplex 0 => (Φ : X.carrier → Y.carrier) :=
    .const 0 Φ.isLocalDiffeomorph Φ.injective
  have hcol : ∀ b k z, (Y.collarStrip b k).toFun z = Φ ((X.collarStrip b k).toFun z) := by
    intro b' k z
    obtain rfl := Subsingleton.elim b b'
    have hends : ∀ k z, 1 < ‖z.1‖ → ‖z.1‖ < 8 → Φ (X.ends b k z) = Y.ends b k z :=
      fun k z hz hz' => by rw [hXe k z hz hz', hYe k z hz hz', hΦe k z hz hz'.le]
    have h3 : toHalfAnnulus z.1 = z := Subtype.ext (coe_toHalfAnnulus z.2)
    rcases k with k | k
    · have h4 := hends (.inl k) z.1 z.2.1 z.2.2
      simp only [ends, Sum.elim_inl, comp_apply, h3] at h4
      exact h4.symm
    · have h4 := hends (.inr k) (halfTurn z.1) (halfTurn_mem z.2.1 z.2.2).1
        (halfTurn_mem z.2.1 z.2.2).2
      simp only [ends, Sum.elim_inr, comp_apply,
        halfTurn_halfTurn (norm_pos_iff.1 (one_pos.trans z.2.1)), h3] at h4
      exact h4.symm
  refine ⟨fun _ => Φ, ⟨⟨hφ, fun b' x v => ?_, fun b x y hxy => ?_⟩, fun _ => Φ.surjective,
    fun k b z => (hcol b (.inl k) z).symm, fun k b z => (hcol b (.inr k) z).symm⟩,
    fun _ k => hΦV (.inr k)⟩
  · obtain rfl := Subsingleton.elim b b'
    exact ho.exists_eq ho' (X.isComplexFamily.comp_self b) (Y.isComplexFamily.comp_self b) (hΦ x) v
  · rcases (X.endsAt x).eq_empty_or_nonempty with hx | hx
    · obtain ⟨k, hk⟩ := (hp' x).1 hx
      rw [label_eq_of_endsAt_eq_empty (hXc _) ((hp' _).2 ⟨k, mem_connectedComponent⟩) hk, hpq k]
      exact label_eq_of_endsAt_eq_empty (hYc _) ((hq' _).2 ⟨k, mem_connectedComponent⟩)
        ((show Φ x = y from hxy) ▸ hΦV (.inr k) _ hk)
    · obtain ⟨k, hk⟩ := he.exists_mem_connectedComponentIn_of_components h8 hR (hXc _)
        ((nonempty_endsAt_iff hR he hXe).1 hx) x.2
      rw [mem_connectedComponentIn_iff (x := ⟨_, hb k _ h1⟩), mk_wide_edgePoint hR he hXe k h1 rfl,
        if_neg (by norm_num)] at hk
      rw [label_eq_of_mk_eq_side hk.symm, label_eq_of_mk_eq_side (X := Y) (x := y)
        (e := k) (s := k.isRight)]
      rw [← mapParts_side hφ (fun b z => hcol b k z), hk, hφ.mapParts_mk b hxy]

/-- **The classification** of simply connected surfaces with open boundaries. -/
theorem IsThick.exists_isSmoothIso {X Y : SurfaceFamily α β 0} (hX : X.IsThick) (hY : Y.IsThick)
    [Nonempty (Fin α.numOpen ⊕ Fin β.numOpen)] [SimplyConnectedSpace X.carrier]
    [SimplyConnectedSpace Y.carrier] (h : X.next = Y.next) : ∃ φ, IsSmoothIso X Y φ := by
  have hs : ∀ (Z : SurfaceFamily α β 0) [SimplyConnectedSpace Z.carrier] (x : Z.carrier),
      SimplyConnectedSpace (connectedComponent x) ∧ (Z.endsAt x).Nonempty := fun Z _ x => by
    have h1 := PreconnectedSpace.connectedComponent_eq_univ x
    refine ⟨?_, Classical.arbitrary _, Classical.arbitrary _, middlePoint 0, (middlePoint 0).2,
      h1 ▸ mem_univ _⟩
    rw [h1]
    exact (Homeomorph.Set.univ Z.carrier).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨φ, hφ, -⟩ := hX.exists_isSmoothIso_of_components hY (fun x => (hs X x).1)
    (fun x => (hs Y x).1) h (κ := Empty) (p := fun k => k.elim) (q := fun k => k.elim)
    (fun k => k.elim) (fun x => by simp [(hs X x).2.ne_empty]) (fun k => k.elim)
    (fun x => by simp [(hs Y x).2.ne_empty]) fun k => k.elim
  exact ⟨φ, hφ⟩

end StatementNotions.OpenModuli.SurfaceFamily
