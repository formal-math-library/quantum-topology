/-
Isotopies of plane diagrams of tangles in terms of the plane diagrams themselves.
-/
import Canon.Lemmas.Links3.Proofs.Tangle.GenericJoined
import Canon.Lemmas.Tangle.DepthDiagram
import Canon.Lemmas.Tangle.DiagramChain
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Lemmas.Tangle.IsolatedCrossings
import Canon.Lemmas.Tangle.VerticalEndsGeneric
import Canon.Tangle.PlaneDiagram

/-!
# Isotopies of plane diagrams and plane diagrams

`TangleB.DiagramIsotopic` compares tangles in generic position.  The plane diagram of such a tangle
is `TangleB.planeDiagram`: the image of the projection with the crossing data.  Two tangles in one
box have isotopic plane diagrams exactly when their plane diagrams belong to a one-parameter family
of plane diagrams.  In particular tangles with the same plane diagram have isotopic plane diagrams,
whatever their depths and parametrisations.

The proof flattens a tangle: it gives every point a new depth that depends on the plane diagram
alone, namely on the point of the plane and on the tangent line there, and that has the old order at
the double points.  Tangles with the same plane diagram are flattened to tangles with the same
points.

## Main results

* `TangleB.diagramIsotopic_of_planeDiagram_eq`: tangles with the same plane diagram.
* `TangleB.diagramIsotopic_iff_exists_planeDiagram_eq`: isotopies of plane diagrams.
-/

open Set Filter Topology
open scoped ContDiff

namespace TangleB

variable {a c a' c' : ℕ} {T : TangleB a c}

/-! ### Tangent lines of the image -/

/-- Two plane curves that meet at parameters tending to `x` and `y` have parallel velocities at `x`
and `y`. -/
private theorem det2_deriv_eq_zero {α β : ℝ → ℝ × ℝ} {x y : ℝ} (hα : DifferentiableAt ℝ α x)
    (hβ : DifferentiableAt ℝ β y) {L : Filter ℝ} [L.NeBot] {t : ℝ → ℝ} (hs : Tendsto id L (𝓝 x))
    (ht : Tendsto t L (𝓝 y)) (hne : ∀ᶠ s in L, s ≠ x) (heq : ∀ᶠ s in L, α s = β (t s))
    (h0 : α x = β y) : det2 (deriv α x) (deriv β y) = 0 := by
  have h1 : Tendsto (fun s => dslope α x s) L (𝓝 (deriv α x)) := by
    have h := (continuousAt_dslope_same.2 hα).tendsto.comp hs
    rwa [dslope_same] at h
  have h2 : Tendsto (fun s => dslope β y (t s)) L (𝓝 (deriv β y)) := by
    have h := (continuousAt_dslope_same.2 hβ).tendsto.comp ht
    rwa [dslope_same] at h
  have hc : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => det2 p.1 p.2 := by
    unfold det2
    fun_prop
  refine tendsto_nhds_unique ((hc.tendsto _).comp (h1.prodMk_nhds h2))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [hne, heq] with s hs he
  have e : (s - x) • dslope α x s = (t s - y) • dslope β y (t s) := by
    rw [sub_smul_dslope, sub_smul_dslope, he, h0]
  have e' : (s - x) * det2 (dslope α x s) (dslope β y (t s)) = 0 := by
    have h3 := congrArg (fun u => det2 u (dslope β y (t s))) e
    simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h3 ⊢
    linear_combination h3
  exact ((mul_eq_zero.1 e').resolve_left (sub_ne_zero.2 hs)).symm

/-- If the image of the projection of a tangle lies in that of a second one, then every tangent line
of the first image is one of the second. -/
private theorem exists_parallel_jet {T' : TangleB a' c'}
    (h : proj '' T.carrier ⊆ proj '' T'.carrier) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets) :
    ∃ j' ∈ T'.jets, proj j'.1 = proj j.1 ∧ det2 (proj j.2) (proj j'.2) = 0 := by
  obtain ⟨κ, x, hx, rfl⟩ := T.mem_jets_iff_comp.1 hj
  have hex : ∀ s ∈ Icc (0 : ℝ) 1, ∃ q : (Fin a' ⊕ Fin c') × ℝ, q.2 ∈ Icc (0 : ℝ) 1 ∧
      proj (T.comp κ s) = proj (T'.comp q.1 q.2) := by
    intro s hs
    obtain ⟨p, hp, e⟩ := h (mem_image_of_mem _ (T.mem_carrier_iff_comp.2 ⟨κ, s, hs, rfl⟩))
    obtain ⟨κ', t, ht, rfl⟩ := T'.mem_carrier_iff_comp.1 hp
    exact ⟨(κ', t), ht, e.symm⟩
  have : Nonempty (Fin a' ⊕ Fin c') := ⟨(hex x hx).choose.1⟩
  choose! q hq using hex
  -- the parameters of the second tangle have a limit along an ultrafilter
  have hL : (𝓝[≠] x ⊓ 𝓟 (Icc (0 : ℝ) 1)).NeBot :=
    uniqueDiffWithinAt_iff_accPt.1 (uniqueDiffOn_Icc zero_lt_one x hx)
  set U : Ultrafilter ℝ := Ultrafilter.of (𝓝[≠] x ⊓ 𝓟 (Icc (0 : ℝ) 1)) with hU
  have hUL : (U : Filter ℝ) ≤ 𝓝[≠] x ⊓ 𝓟 (Icc (0 : ℝ) 1) := Ultrafilter.of_le _
  have hUI : ∀ᶠ s in (U : Filter ℝ), s ∈ Icc (0 : ℝ) 1 :=
    (hUL.trans inf_le_right) (mem_principal_self _)
  have hUx : (U : Filter ℝ) ≤ 𝓝[≠] x := hUL.trans inf_le_left
  obtain ⟨p, hp, hpU⟩ := (isCompact_univ.prod isCompact_Icc :
    IsCompact ((univ : Set (Fin a' ⊕ Fin c')) ×ˢ Icc (0 : ℝ) 1)).ultrafilter_le_nhds (U.map q)
    (le_principal_iff.2 (hUI.mono fun s hs => ⟨mem_univ _, (hq s hs).1⟩))
  have hqU : Tendsto q U (𝓝 p) := hpU
  have hκ : ∀ᶠ s in (U : Filter ℝ), (q s).1 = p.1 :=
    ((continuous_fst.tendsto p).comp hqU).eventually_mem ((isOpen_discrete {p.1}).mem_nhds rfl)
  have ht : Tendsto (fun s => (q s).2) U (𝓝 p.2) := (continuous_snd.tendsto p).comp hqU
  have hid : Tendsto id (U : Filter ℝ) (𝓝 x) := hUx.trans nhdsWithin_le_nhds
  have heq : ∀ᶠ s in (U : Filter ℝ), proj (T.comp κ s) = proj (T'.comp p.1 (q s).2) := by
    filter_upwards [hUI, hκ] with s hs e
    rw [← e]
    exact (hq s hs).2
  have hpc : Continuous (proj : ℝ × ℝ × ℝ → ℝ × ℝ) := by
    unfold proj
    fun_prop
  have hd : ∀ {a c : ℕ} (T : TangleB a c) (κ) (t : ℝ),
      HasDerivAt (fun t => proj (T.comp κ t)) (proj (deriv (T.comp κ) t)) t := by
    intro a c T κ t
    have h1 := ((T.comp_contDiff κ).differentiable (by simp) t).hasDerivAt
    exact h1.fst.prodMk h1.snd.snd
  have h0 : proj (T.comp κ x) = proj (T'.comp p.1 p.2) :=
    tendsto_nhds_unique (((hpc.comp (T.comp_contDiff κ).continuous).tendsto x).comp hid)
      ((((hpc.comp (T'.comp_contDiff p.1).continuous).tendsto p.2).comp ht).congr'
        (heq.mono fun s hs => hs.symm))
  refine ⟨(T'.comp p.1 p.2, deriv (T'.comp p.1) p.2), T'.mem_jets_iff_comp.2 ⟨p.1, p.2, hp.2, rfl⟩,
    h0.symm, ?_⟩
  have h3 := det2_deriv_eq_zero (hd T κ x).differentiableAt (hd T' p.1 p.2).differentiableAt hid ht
    (hUx self_mem_nhdsWithin) heq h0
  rwa [(hd T κ x).deriv, (hd T' p.1 p.2).deriv] at h3

/-! ### Flattening -/

/-- A smooth vector field on the plane has any given values at finitely many points. -/
private theorem exists_contDiff_forall_mem_eq {K : Set (ℝ × ℝ)} (hK : K.Finite)
    (f : ℝ × ℝ → ℝ × ℝ) : ∃ V : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ V ∧ ∀ x ∈ K, V x = f x := by
  induction K, hK using Set.Finite.induction_on with
  | empty => exact ⟨0, contDiff_const, by simp⟩
  | @insert x K hx hK ih =>
    obtain ⟨V, hV, h⟩ := ih
    set g : ℝ × ℝ → ℝ := fun y => ∏ l ∈ hK.toFinset, ((y.1 - l.1) ^ 2 + (y.2 - l.2) ^ 2) with hg
    have hgc : ContDiff ℝ ∞ g := contDiff_prod fun l _ => by fun_prop
    have hgx : g x ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun l hl h0 => hx ?_
      have h1 : x = l := Prod.ext (by nlinarith [sq_nonneg (x.1 - l.1), sq_nonneg (x.2 - l.2)])
        (by nlinarith [sq_nonneg (x.1 - l.1), sq_nonneg (x.2 - l.2)])
      exact h1 ▸ hK.mem_toFinset.1 hl
    refine ⟨fun y => V y + (g y / g x) • (f x - V x),
      hV.add ((hgc.div_const _).smul contDiff_const), ?_⟩
    rintro y (rfl | hy)
    · simp [div_self hgx]
    · have h0 : g y = 0 := Finset.prod_eq_zero (hK.mem_toFinset.2 hy) (by ring)
      simp [h0, h y hy]

/-- The depth that a vector field `V` on the plane gives to the point `x` of a plane diagram in the
strip of height `h` with tangent vector `u`; it depends on the tangent line only. -/
private noncomputable def flatDepth (V : ℝ × ℝ → ℝ × ℝ) (h : ℝ) (x u : ℝ × ℝ) : ℝ :=
  (x.2 * (h - x.2) * det2 (V x) u) ^ 2 /
    ((x.2 * (h - x.2) * det2 (V x) u) ^ 2 + (u.1 ^ 2 + u.2 ^ 2))

/-- A nonzero vector of the plane has positive length. -/
private theorem sq_add_sq_pos {u : ℝ × ℝ} (hu : u ≠ 0) : 0 < u.1 ^ 2 + u.2 ^ 2 := by
  rcases eq_or_ne u.1 0 with h1 | h1
  · have h2 : u.2 ≠ 0 := fun h2 => hu (Prod.ext h1 h2)
    positivity
  · positivity

/-- Parallel tangent vectors give the same depth. -/
private theorem flatDepth_eq_of_det2_eq_zero (V : ℝ × ℝ → ℝ × ℝ) (h : ℝ) (x : ℝ × ℝ) {u v : ℝ × ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : det2 u v = 0) : flatDepth V h x u = flatDepth V h x v := by
  have hu' := sq_add_sq_pos hu
  have hv' := sq_add_sq_pos hv
  unfold flatDepth
  rw [div_eq_div_iff (by positivity) (by positivity)]
  simp only [det2] at huv ⊢
  linear_combination (x.2 * (h - x.2)) ^ 2 * (-(V x).1 ^ 2 * (u.2 * v.1 + v.2 * u.1) -
    2 * (V x).1 * (V x).2 * (u.2 * v.2 - u.1 * v.1) + (V x).2 ^ 2 * (u.1 * v.2 + v.1 * u.2)) * huv

/-- The depth of a flattened point lies in `[0, 1)`. -/
private theorem flatDepth_mem_Ico (V : ℝ × ℝ → ℝ × ℝ) (h : ℝ) (x : ℝ × ℝ) {u : ℝ × ℝ} (hu : u ≠ 0) :
    flatDepth V h x u ∈ Ico (0 : ℝ) 1 := by
  have hu' := sq_add_sq_pos hu
  unfold flatDepth
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

/-- **Flattening a tangle.**  If the depths given by a smooth vector field have the order of the
depths of the tangle at the double points, then they are the depths of a tangle in the same box with
the same projection. -/
private theorem exists_flat (hT : T.HasGenericProjection) {V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiff ℝ ∞ V)
    (hord : ∀ j ∈ T.jets, ∀ j' ∈ T.jets, proj j.1 = proj j'.1 → (j.1.2.1 < j'.1.2.1 ↔
      flatDepth V T.height (proj j.1) (proj j.2) < flatDepth V T.height (proj j'.1) (proj j'.2))) :
    ∃ S : TangleB a c, S.width = T.width ∧ S.height = T.height ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, S.arc i t = ((T.arc i t).1,
        flatDepth V T.height (proj (T.arc i t)) (proj (deriv (T.arc i) t)), (T.arc i t).2.2)) ∧
      ∀ j t, S.circle j t = ((T.circle j t).1,
        flatDepth V T.height (proj (T.circle j t)) (proj (deriv (T.circle j) t)),
          (T.circle j t).2.2) := by
  -- the depths of a smooth curve, with a summand in the denominator that keeps it positive
  set D : (ℝ → ℝ × ℝ × ℝ) → (ℝ → ℝ) → ℝ → ℝ := fun γ ρ t =>
    ((γ t).2.2 * (T.height - (γ t).2.2) * det2 (V (proj (γ t))) (proj (deriv γ t))) ^ 2 /
      (((γ t).2.2 * (T.height - (γ t).2.2) * det2 (V (proj (γ t))) (proj (deriv γ t))) ^ 2 +
        ((deriv γ t).1 ^ 2 + (deriv γ t).2.2 ^ 2 + ρ t)) with hD
  have hDs : ∀ {γ : ℝ → ℝ × ℝ × ℝ} {ρ : ℝ → ℝ}, ContDiff ℝ ∞ γ → ContDiff ℝ ∞ ρ →
      (∀ t, 0 < (deriv γ t).1 ^ 2 + (deriv γ t).2.2 ^ 2 + ρ t) →
      ContDiff ℝ ∞ fun t => ((γ t).1, D γ ρ t, (γ t).2.2) := by
    intro γ ρ hγ hρ hpos
    have hγ' : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
    have h1 : ContDiff ℝ ∞ fun t => V (proj (γ t)) := hV.comp (by unfold proj; fun_prop)
    have h2 : ContDiff ℝ ∞ fun t => ((γ t).2.2 * (T.height - (γ t).2.2) *
        det2 (V (proj (γ t))) (proj (deriv γ t))) ^ 2 := by
      simp only [det2, proj] at h1 ⊢
      fun_prop
    have h3 : ContDiff ℝ ∞ fun t => (deriv γ t).1 ^ 2 + (deriv γ t).2.2 ^ 2 + ρ t := by fun_prop
    have h4 : ContDiff ℝ ∞ (D γ ρ) := h2.div (h2.add h3) fun t => by
      have := hpos t
      positivity
    fun_prop
  have hDd : ∀ {γ : ℝ → ℝ × ℝ × ℝ} {ρ : ℝ → ℝ} {t : ℝ}, ContDiff ℝ ∞ γ →
      ContDiff ℝ ∞ (fun t => ((γ t).1, D γ ρ t, (γ t).2.2)) → proj (deriv γ t) ≠ 0 →
      deriv (fun t => ((γ t).1, D γ ρ t, (γ t).2.2)) t ≠ 0 := by
    intro γ ρ t hγ hs hne h0
    have h1 := (hγ.differentiable (by simp) t).hasDerivAt
    have h2 := (hs.differentiable (by simp) t).hasDerivAt
    have h3 : HasDerivAt (fun t => proj (γ t)) (proj (deriv γ t)) t := h1.fst.prodMk h1.snd.snd
    have h4 : HasDerivAt (fun t => proj (γ t))
        (proj (deriv (fun t => ((γ t).1, D γ ρ t, (γ t).2.2)) t)) t := h2.fst.prodMk h2.snd.snd
    rw [h0] at h4
    exact hne (h3.unique h4)
  -- the summand
  set ρ : ℝ → ℝ := fun t => expNegInvGlue (-t) + expNegInvGlue (t - 1) with hρ
  have hρs : ContDiff ℝ ∞ ρ :=
    (expNegInvGlue.contDiff.comp contDiff_neg).add
      (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const))
  have hρ0 : ∀ t ∈ Icc (0 : ℝ) 1, ρ t = 0 := fun t ht => by
    simp only [hρ, expNegInvGlue.zero_of_nonpos (neg_nonpos.2 ht.1),
      expNegInvGlue.zero_of_nonpos (sub_nonpos.2 ht.2), add_zero]
  have hpa : ∀ i t, 0 < (deriv (T.arc i) t).1 ^ 2 + (deriv (T.arc i) t).2.2 ^ 2 + ρ t := by
    intro i t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · rw [hρ0 t ht, add_zero]
      exact sq_add_sq_pos (hT.1 _ (Or.inl ⟨i, t, ht, rfl⟩))
    · have h1 := expNegInvGlue.nonneg (-t)
      have h2 := expNegInvGlue.nonneg (t - 1)
      have h3 : 0 < ρ t := by
        rcases lt_or_ge t 0 with h0 | h0
        · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos (neg_pos.2 h0)) h2
        · exact add_pos_of_nonneg_of_pos h1
            (expNegInvGlue.pos_of_pos (sub_pos.2 (not_le.1 fun h => ht ⟨h0, h⟩)))
      positivity
  have hpc : ∀ j t, 0 < (deriv (T.circle j) t).1 ^ 2 + (deriv (T.circle j) t).2.2 ^ 2 + 0 := by
    intro j t
    rw [add_zero]
    exact sq_add_sq_pos (hT.1 _ (Or.inr ⟨j, t, rfl⟩))
  have ea : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, D (T.arc i) ρ t =
      flatDepth V T.height (proj (T.arc i t)) (proj (deriv (T.arc i) t)) := fun i t ht => by
    simp only [hD, hρ0 t ht, add_zero]
    rfl
  have ec : ∀ j t, D (T.circle j) 0 t =
      flatDepth V T.height (proj (T.circle j t)) (proj (deriv (T.circle j) t)) := fun j t => by
    simp only [hD, Pi.zero_apply, add_zero]
    rfl
  -- flattened points are equal only if the points are equal
  have key : ∀ j ∈ T.jets, ∀ j' ∈ T.jets,
      (j.1.1, flatDepth V T.height (proj j.1) (proj j.2), j.1.2.2) =
        (j'.1.1, flatDepth V T.height (proj j'.1) (proj j'.2), j'.1.2.2) → j.1 = j'.1 := by
    intro j hj j' hj' h
    obtain ⟨hx, hyz⟩ := Prod.mk.inj h
    obtain ⟨hy, hz⟩ := Prod.mk.inj hyz
    have h1 := hord j hj j' hj' (Prod.ext hx hz)
    have h2 := hord j' hj' j hj (Prod.ext hx.symm hz.symm)
    rw [hy, lt_self_iff_false, iff_false] at h1
    rw [hy, lt_self_iff_false, iff_false] at h2
    exact Prod.ext hx (Prod.ext (le_antisymm (not_lt.1 h2) (not_lt.1 h1)) hz)
  have hja : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t, deriv (T.arc i) t) ∈ T.jets :=
    fun i t ht => Or.inl ⟨i, t, ht, rfl⟩
  have hjc : ∀ j t, (T.circle j t, deriv (T.circle j) t) ∈ T.jets := fun j t => Or.inr ⟨j, t, rfl⟩
  have hend : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t ∈ endLines T.width T.height →
      ((T.arc i t).1, D (T.arc i) ρ t, (T.arc i t).2.2) ∈ endLines T.width T.height := by
    rintro i t ht ⟨h1, h2, -, h3⟩
    refine ⟨h1, h2, ?_, h3⟩
    have h0 : (T.arc i t).2.2 * (T.height - (T.arc i t).2.2) = 0 := by
      rcases h3 with h3 | h3 <;> simp [h3]
    simp [hD, h0]
  refine ⟨{
    width := T.width
    height := T.height
    width_pos := T.width_pos
    height_pos := T.height_pos
    arc := fun i t => ((T.arc i t).1, D (T.arc i) ρ t, (T.arc i t).2.2)
    circle := fun j t => ((T.circle j t).1, D (T.circle j) 0 t, (T.circle j t).2.2)
    arc_contDiff := fun i => hDs (T.arc_contDiff i) hρs (hpa i)
    circle_contDiff := fun j => hDs (T.circle_contDiff j) contDiff_const (hpc j)
    circle_periodic := fun j t => by
      have h1 := T.circle_periodic j t
      have h2 := deriv_add_intCast_of_periodic (T.circle_periodic j) t 1
      rw [Int.cast_one] at h2
      simp only [ec, h1, h2]
    arc_deriv_ne_zero := fun i t ht =>
      hDd (T.arc_contDiff i) (hDs (T.arc_contDiff i) hρs (hpa i)) (hT.1 _ (hja i t ht))
    circle_deriv_ne_zero := fun j t =>
      hDd (T.circle_contDiff j) (hDs (T.circle_contDiff j) contDiff_const (hpc j))
        (hT.1 _ (hjc j t))
    arc_injective := fun i i' t ht t' ht' h => by
      rw [ea i t ht, ea i' t' ht'] at h
      exact T.arc_injective i i' t ht t' ht' (key _ (hja i t ht) _ (hja i' t' ht') h)
    circle_injective := fun j j' t ht t' ht' h => by
      rw [ec j t, ec j' t'] at h
      exact T.circle_injective j j' t ht t' ht' (key _ (hjc j t) _ (hjc j' t') h)
    arc_ne_circle := fun i j t ht t' h => by
      rw [ea i t ht, ec j t'] at h
      exact T.arc_ne_circle i j t ht t' (key _ (hja i t ht) _ (hjc j t') h)
    arc_mem_openBox := fun i t ht => by
      obtain ⟨h1, h2, -, -, h3, h4⟩ := T.arc_mem_openBox i t ht
      have ht' := Ioo_subset_Icc_self ht
      have h5 := flatDepth_mem_Ico V T.height (proj (T.arc i t)) (hT.1 _ (hja i t ht'))
      rw [← ea i t ht'] at h5
      exact ⟨h1, h2, neg_one_lt_zero.trans_le h5.1, h5.2, h3, h4⟩
    circle_mem_openBox := fun j t => by
      obtain ⟨h1, h2, -, -, h3, h4⟩ := T.circle_mem_openBox j t
      have h5 := flatDepth_mem_Ico V T.height (proj (T.circle j t)) (hT.1 _ (hjc j t))
      rw [← ec j t] at h5
      exact ⟨h1, h2, neg_one_lt_zero.trans_le h5.1, h5.2, h3, h4⟩
    arc_zero_mem := fun i => hend i 0 (left_mem_Icc.2 zero_le_one) (T.arc_zero_mem i)
    arc_one_mem := fun i => hend i 1 (right_mem_Icc.2 zero_le_one) (T.arc_one_mem i) }, rfl, rfl,
    fun i t ht => ?_, fun j t => ?_⟩
  · exact congrArg (fun y => ((T.arc i t).1, y, (T.arc i t).2.2)) (ea i t ht)
  · exact congrArg (fun y => ((T.circle j t).1, y, (T.circle j t).2.2)) (ec j t)

/-! ### Tangles with the same plane diagram -/

/-- The crossing data of a plane diagram name, up to multiples, one tangent vector in front and one
behind at every double point. -/
private theorem det2_of_mem_planeDiagram (hT : T.HasGenericProjection) {x v v' w w' : ℝ × ℝ}
    (h : (x, v, v') ∈ (T.planeDiagram hT).2) (h' : (x, w, w') ∈ (T.planeDiagram hT).2) :
    det2 v w = 0 ∧ det2 v w' ≠ 0 := by
  obtain ⟨j, hj, j', hj', hf, hx, ⟨r, hr, hv⟩, -⟩ := h
  obtain ⟨i, hi, i', hi', hf', hx', ⟨s, hs, hw⟩, s', hs', hw'⟩ := h'
  have hmem : ∀ j ∈ T.jets, j.1 ∈ T.carrier := fun j hj => by
    rw [carrier_eq_image_jets]
    exact mem_image_of_mem _ hj
  have hp : proj j.1 = proj i.1 := hx.symm.trans hx'
  have hne : i.1 ≠ i'.1 := fun e => lt_irrefl _ (e ▸ hf'.2)
  -- the two points in front agree
  have e : j.1 = i.1 := by
    rcases hT.2.2 _ (hmem j hj) _ (hmem i hi) _ (hmem i' hi') hp hf'.1 with e | e | e
    · exact e
    · exact absurd e hne
    · rcases hT.2.2 _ (hmem j' hj') _ (hmem i hi) _ (hmem i' hi') (hf.1.symm.trans hp) hf'.1 with
        e' | e' | e'
      · exact absurd (hf'.2.trans (e ▸ hf.2)) (e' ▸ lt_irrefl _)
      · exact absurd e' hne
      · exact absurd hf.2 (e.trans e'.symm ▸ lt_irrefl _)
  have e2 := snd_eq_of_mem_jets hj hi e
  simp only at hv hw hw'
  rw [hv, hw, hw', e2, det2_smul_smul, det2_smul_smul]
  exact ⟨by simp [det2, mul_comm], mul_ne_zero (mul_ne_zero hr hs') (hT.2.1 _ hi _ hi' hne hf'.1)⟩

/-- The depths of flattened points have the order of the depths of the points, if the vector field
is tangent to the branch in front at every double point. -/
private theorem lt_iff_flatDepth_lt (hT : T.HasGenericProjection) {V : ℝ × ℝ → ℝ × ℝ}
    (hV : ∀ j ∈ T.jets, ∀ j' ∈ T.jets, InFront j.1 j'.1 →
      det2 (V (proj j.1)) (proj j.2) = 0 ∧ det2 (V (proj j.1)) (proj j'.2) ≠ 0)
    {j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets) (hj' : j' ∈ T.jets)
    (h : proj j.1 = proj j'.1) : j.1.2.1 < j'.1.2.1 ↔
      flatDepth V T.height (proj j.1) (proj j.2) <
        flatDepth V T.height (proj j'.1) (proj j'.2) := by
  have key : ∀ {j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}, j ∈ T.jets → j' ∈ T.jets → InFront j.1 j'.1 →
      flatDepth V T.height (proj j.1) (proj j.2) <
        flatDepth V T.height (proj j'.1) (proj j'.2) := by
    intro j j' hj hj' hf
    obtain ⟨h1, h2⟩ := hV j hj j' hj' hf
    have hz : j.1.2.2 * (T.height - j.1.2.2) ≠ 0 := by
      obtain ⟨-, ez⟩ := Prod.mk.inj hf.1
      have hb : ∀ i ∈ T.jets, i.1.2.2 * (T.height - i.1.2.2) = 0 → i.1.2.1 = 0 := by
        intro i hi h0
        have hi' : i.1 ∈ T.carrier := by
          rw [carrier_eq_image_jets]
          exact mem_image_of_mem _ hi
        rcases T.mem_openBox_or_mem_endLines hi' with h3 | h3
        · exact absurd h0 (mul_pos h3.2.2.2.2.1 (sub_pos.2 h3.2.2.2.2.2)).ne'
        · exact h3.2.2.1
      intro h0
      exact absurd hf.2 (by rw [hb j hj h0, hb j' hj' (ez ▸ h0)]; exact lt_irrefl _)
    have h3 := sq_add_sq_pos (hT.1 j' hj')
    have h4 : flatDepth V T.height (proj j.1) (proj j.2) = 0 := by simp [flatDepth, h1]
    rw [h4, ← hf.1]
    unfold flatDepth
    have h5 : 0 < ((proj j.1).2 * (T.height - (proj j.1).2) *
        det2 (V (proj j.1)) (proj j'.2)) ^ 2 := by
      have := mul_ne_zero hz h2
      exact sq_pos_of_ne_zero this
    positivity
  rcases lt_trichotomy j.1.2.1 j'.1.2.1 with hy | hy | hy
  · exact iff_of_true hy (key hj hj' ⟨h, hy⟩)
  · have e : j.1 = j'.1 := Prod.ext (Prod.mk.inj h).1 (Prod.ext hy (Prod.mk.inj h).2)
    rw [e, snd_eq_of_mem_jets hj hj' e]
    exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  · exact iff_of_false hy.not_gt (key hj' hj ⟨h.symm, hy⟩).not_gt

/-- The points of a tangle with their flattened depths. -/
private def flatImage (T : TangleB a c) (V : ℝ × ℝ → ℝ × ℝ) (h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  (fun j => (j.1.1, flatDepth V h (proj j.1) (proj j.2), j.1.2.2)) '' T.jets

/-- The flattened points depend only on the image of the projection. -/
private theorem flatImage_subset {T' : TangleB a' c'} (hT : T.HasGenericProjection)
    (hT' : T'.HasGenericProjection) (h : proj '' T.carrier ⊆ proj '' T'.carrier)
    (V : ℝ × ℝ → ℝ × ℝ) (l : ℝ) : flatImage T V l ⊆ flatImage T' V l := by
  rintro _ ⟨j, hj, rfl⟩
  obtain ⟨j', hj', hp, hd⟩ := exists_parallel_jet h hj
  obtain ⟨hx, hz⟩ := Prod.mk.inj hp
  refine ⟨j', hj', Prod.ext hx (Prod.ext ?_ hz)⟩
  exact (congrArg (fun x => flatDepth V l x (proj j'.2)) hp).trans
    (flatDepth_eq_of_det2_eq_zero V l (proj j.1) (hT.1 j hj) (hT'.1 j' hj') hd).symm

/-- A tangle in generic position has the plane diagram of a flattened tangle, up to isotopy. -/
private theorem exists_diagramIsotopic_flat (hT : T.HasGenericProjection) {V : ℝ × ℝ → ℝ × ℝ}
    (hV : ContDiff ℝ ∞ V) (hVT : ∀ j ∈ T.jets, ∀ j' ∈ T.jets, InFront j.1 j'.1 →
      det2 (V (proj j.1)) (proj j.2) = 0 ∧ det2 (V (proj j.1)) (proj j'.2) ≠ 0) :
    ∃ S : TangleB a c, T.DiagramIsotopic S ∧ S.carrier = flatImage T V T.height := by
  have hord := fun j hj j' hj' => lt_iff_flatDepth_lt hT hVT (j := j) (j' := j') hj hj'
  obtain ⟨S, hw, hh, ha, hc⟩ := exists_flat hT hV hord
  refine ⟨S, diagramIsotopic_of_proj_eq hT hw.symm hh.symm (fun i t ht => by rw [ha i t ht]; rfl)
    (fun j t => by rw [hc]; rfl) (fun i i' t ht t' ht' e => ?_) (fun j j' t t' e => ?_)
    fun i j t ht t' e => ?_, ?_⟩
  · rw [ha i t ht, ha i' t' ht']
    exact hord _ (Or.inl ⟨i, t, ht, rfl⟩) _ (Or.inl ⟨i', t', ht', rfl⟩) e
  · rw [hc j t, hc j' t']
    exact hord _ (Or.inr ⟨j, t, rfl⟩) _ (Or.inr ⟨j', t', rfl⟩) e
  · rw [ha i t ht, hc j t']
    exact hord _ (Or.inl ⟨i, t, ht, rfl⟩) _ (Or.inr ⟨j, t', rfl⟩) e
  · ext p
    constructor
    · rintro (hp | hp)
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
        exact ⟨_, Or.inl ⟨i, t, ht, rfl⟩, (ha i t ht).symm⟩
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
        exact ⟨_, Or.inr ⟨j, t, rfl⟩, (hc j t).symm⟩
    · rintro ⟨j, ⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩, rfl⟩
      · exact Or.inl (mem_iUnion.2 ⟨i, t, ht, ha i t ht⟩)
      · exact Or.inr (mem_iUnion.2 ⟨k, t, hc k t⟩)

/-- Isotopies of plane diagrams compose, also when the second one starts at another tangle with the
points at which the first one ends. -/
private theorem DiagramIsotopic.comp {S T' T'' : TangleB a c} (h : T.DiagramIsotopic S)
    (hw : S.width = T'.width) (hh : S.height = T'.height) (hc : S.carrier = T'.carrier)
    (h' : T'.DiagramIsotopic T'') : T.DiagramIsotopic T'' := by
  obtain ⟨D, hDw, hDh, hDc, hD⟩ := Published3.Links.diagramIsotopic_iff_exists_genericJoined.1 h
  obtain ⟨hw', hh', F, hF, hE, hg, hw0, hh0, hc0, hc1⟩ := h'
  have h2 : D.DiagramIsotopic T'' := ⟨(hDw.trans hw).trans hw', (hDh.trans hh).trans hh', F, hF, hE,
    hg, hw0.trans (hDw.trans hw).symm, hh0.trans (hDh.trans hh).symm, hc0.trans (hDc.trans hc).symm,
    hc1⟩
  obtain ⟨D', hw2, hh2, hc2, hD'⟩ := Published3.Links.diagramIsotopic_iff_exists_genericJoined.1 h2
  exact Published3.Links.diagramIsotopic_iff_exists_genericJoined.2
    ⟨D', hw2, hh2, hc2, hD.trans hD'⟩

/-- **The plane diagram determines the isotopy class of plane diagrams.**  Two tangles in generic
position in one box with the same plane diagram, that is, the same image in the `(x, z)`-plane and
the same crossing data, have isotopic plane diagrams. -/
theorem diagramIsotopic_of_planeDiagram_eq {T' : TangleB a c} (hT : T.HasGenericProjection)
    (hT' : T'.HasGenericProjection) (hw : T.width = T'.width) (hh : T.height = T'.height)
    (h : T.planeDiagram hT = T'.planeDiagram hT') : T.DiagramIsotopic T' := by
  classical
  -- a vector field tangent to the branch in front at every double point
  obtain ⟨V, hV, hVe⟩ := exists_contDiff_forall_mem_eq (finite_crossings_of_hasGenericProjection hT)
    fun x => if hx : ∃ v v', (x, v, v') ∈ (T.planeDiagram hT).2 then hx.choose else 0
  have hsep : ∀ x v v', (x, v, v') ∈ (T.planeDiagram hT).2 →
      det2 (V x) v = 0 ∧ det2 (V x) v' ≠ 0 := by
    intro x v v' hv
    have hex : ∃ v v', (x, v, v') ∈ (T.planeDiagram hT).2 := ⟨v, v', hv⟩
    have hx : x ∈ T.crossings := by
      obtain ⟨j, hj, j', hj', hf, hx, -⟩ := hv
      have hmem : ∀ j ∈ T.jets, j.1 ∈ T.carrier := fun j hj => by
        rw [carrier_eq_image_jets]
        exact mem_image_of_mem _ hj
      exact ⟨j.1, hmem j hj, j'.1, hmem j' hj', fun e => lt_irrefl _ (e ▸ hf.2), hx.symm,
        hf.1.symm.trans hx.symm⟩
    obtain ⟨w', hw'⟩ := hex.choose_spec
    rw [hVe x hx, dif_pos hex]
    exact det2_of_mem_planeDiagram hT hw' hv
  have hdata : ∀ {S : TangleB a c} (hS : S.HasGenericProjection), ∀ j ∈ S.jets, ∀ j' ∈ S.jets,
      InFront j.1 j'.1 → (proj j.1, proj j.2, proj j'.2) ∈ (S.planeDiagram hS).2 :=
    fun hS j hj j' hj' hf => ⟨j, hj, j', hj', hf, rfl, ⟨1, one_ne_zero, (one_smul _ _).symm⟩, 1,
      one_ne_zero, (one_smul _ _).symm⟩
  -- the two flattened tangles have the same points
  obtain ⟨S, hS, hSc⟩ := exists_diagramIsotopic_flat hT hV fun j hj j' hj' hf =>
    hsep _ _ _ (hdata hT j hj j' hj' hf)
  obtain ⟨S', hS', hSc'⟩ := exists_diagramIsotopic_flat hT' hV fun j hj j' hj' hf =>
    hsep _ _ _ (h ▸ hdata hT' j hj j' hj' hf)
  have himg : proj '' T.carrier = proj '' T'.carrier := congrArg Prod.fst h
  have hc : S.carrier = S'.carrier := by
    rw [hSc, hSc', ← hh]
    exact (flatImage_subset hT hT' himg.le V _).antisymm (flatImage_subset hT' hT himg.ge V _)
  obtain ⟨hw', hh', F, hF, hE, hg, hw0, hh0, hc0, hc1⟩ := hS'
  refine hS.comp (hS.1.symm.trans (hw.trans hw')) (hS.2.1.symm.trans (hh.trans hh')) hc
    ⟨hw'.symm, hh'.symm, fun s => F (1 - s), hF.comp (contDiff_const.sub contDiff_id), hE.comp _,
      fun s => hg _, ?_⟩
  simp only [sub_zero, sub_self]
  exact ⟨(hF.1 1).trans (hw0.trans hw'), (hF.2.1 1).trans (hh0.trans hh'), hc1, hc0⟩

/-- Tangles in one box with the same points have the same plane diagram. -/
private theorem planeDiagram_congr {T' : TangleB a c} (hT : T.HasGenericProjection)
    (hT' : T'.HasGenericProjection) (hw : T.width = T'.width) (hh : T.height = T'.height)
    (hc : T.carrier = T'.carrier) : T.planeDiagram hT = T'.planeDiagram hT' := by
  have key : ∀ {S S' : TangleB a c} (hS : S.HasGenericProjection) (hS' : S'.HasGenericProjection),
      S.width = S'.width → S.height = S'.height → S.carrier = S'.carrier →
        (S'.planeDiagram hS').2 ⊆ (S.planeDiagram hS).2 := by
    rintro S S' hS hS' hw hh hc d ⟨j, hj, j', hj', hf, hx, ⟨r, hr, hv⟩, r', hr', hv'⟩
    obtain ⟨s, q, h⟩ := exists_isReparam_reverse_of_carrier_eq hw hh hc
    have hjet : ∀ i ∈ S'.jets, ∃ l : ℝ, l ≠ 0 ∧ ∃ v, (i.1, v) ∈ S.jets ∧ i.2 = l • v := by
      intro i hi
      obtain ⟨l, hl, v, hv, e⟩ := h.exists_mem_jets hi
      obtain ⟨l', hl', v', hv', e'⟩ := exists_mem_jets_of_mem_jets_reverse S s q hv
      exact ⟨l * l', mul_ne_zero hl hl', v', hv', by rw [e, mul_smul]; exact congrArg (l • ·) e'⟩
    obtain ⟨l, hl, v, hjv, e⟩ := hjet j hj
    obtain ⟨l', hl', v', hjv', e'⟩ := hjet j' hj'
    exact ⟨_, hjv, _, hjv', hf, hx, ⟨r * l, mul_ne_zero hr hl, by rw [hv, e, proj_smul, smul_smul]⟩,
      r' * l', mul_ne_zero hr' hl', by rw [hv', e', proj_smul, smul_smul]⟩
  exact Prod.ext (congrArg (proj '' ·) hc)
    ((key hT' hT hw.symm hh.symm hc.symm).antisymm (key hT hT' hw hh hc))

/-- **Isotopies of plane diagrams.**  Two tangles in generic position in one box have isotopic plane
diagrams exactly when their plane diagrams, the images in the `(x, z)`-plane with the crossing data,
are the first and the last of a one-parameter family of plane diagrams in the box, those of a smooth
family of tangles in generic position with fixed end points. -/
theorem diagramIsotopic_iff_exists_planeDiagram_eq {T' : TangleB a c} (hT : T.HasGenericProjection)
    (hT' : T'.HasGenericProjection) (hw : T.width = T'.width) (hh : T.height = T'.height) :
    T.DiagramIsotopic T' ↔ ∃ (F : ℝ → TangleB a c) (hF : ∀ s, (F s).HasGenericProjection),
      IsSmoothFamily F ∧ HasFixedEnds F ∧ (F 0).width = T.width ∧ (F 0).height = T.height ∧
        (F 0).planeDiagram (hF 0) = T.planeDiagram hT ∧
          (F 1).planeDiagram (hF 1) = T'.planeDiagram hT' := by
  constructor
  · rintro ⟨-, -, F, hF, hE, hg, hw0, hh0, hc0, hc1⟩
    exact ⟨F, hg, hF, hE, hw0, hh0, planeDiagram_congr _ _ hw0 hh0 hc0,
      planeDiagram_congr _ _ ((hF.1 1).trans (hw0.trans hw)) ((hF.2.1 1).trans (hh0.trans hh)) hc1⟩
  · rintro ⟨F, hg, hF, hE, hw0, hh0, h0, h1⟩
    have hw1 : (F 1).width = T'.width := (hF.1 1).trans (hw0.trans hw)
    have hh1 : (F 1).height = T'.height := (hF.2.1 1).trans (hh0.trans hh)
    have h2 := (diagramIsotopic_of_planeDiagram_eq hT (hg 0) hw0.symm hh0.symm h0.symm).comp rfl rfl
      rfl ⟨(hF.1 1).symm, (hF.2.1 1).symm, F, hF, hE, hg, rfl, rfl, rfl, rfl⟩
    exact h2.comp rfl rfl rfl (diagramIsotopic_of_planeDiagram_eq (hg 1) hT' hw1 hh1 h1)

end TangleB
