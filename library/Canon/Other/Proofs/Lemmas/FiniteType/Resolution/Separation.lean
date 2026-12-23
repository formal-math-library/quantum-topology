import Canon.Other.Proofs.Lemmas.FiniteType.Resolution.Germ
import Canon.Other.Proofs.Lemmas.FiniteType.Resolution.Windows
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Pushing the branches apart at each double point

A singular link in a three-manifold has a family of deformations with one parameter for each
double point: one of the two branches is moved in a chart, within a window around the double
point, by the parameter times a vector that completes the velocities to a positive frame. For
small parameters the double points that are left are those with parameter zero, and there nothing
has moved.

## Main result

* `Canon.SingularProperLink.exists_separation`.
-/

noncomputable section

open scoped Manifold ContDiff Topology Real
open Set Filter Function Module

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {c a : ℕ}

/-- Two independent vectors of a three-dimensional space begin a positive frame. -/
theorem exists_isPositiveFrame_third [FiniteDimensional ℝ E]
    (o : Orientation ℝ E (Fin (finrank ℝ E))) (h : finrank ℝ E = 3) {u v : E}
    (huv : LinearIndependent ℝ ![u, v]) :
    ∃ w, IsPositiveFrame o (![u, v, w] ∘ Fin.cast h) := by
  obtain ⟨g, hg0, hg⟩ := exists_frame_functional o h
  obtain ⟨w, hw⟩ := exists_linearIndependent_snoc_of_lt_finrank huv (by omega)
  have hli : LinearIndependent ℝ ![u, v, w] := by
    have e : Fin.snoc ![u, v] w = ![u, v, w] := funext fun i => by fin_cases i <;> rfl
    rwa [e] at hw
  have hne : g ![u, v, w] ≠ 0 := by
    intro h0
    exact hg0 (g.ext (fun x => by
      rw [g.eq_smul_basis_det (basisOfLinearIndependentOfCardEqFinrank hli (by simp [h]))]
      simp [h0]))
  rcases hne.lt_or_gt with hlt | hgt
  · refine ⟨-w, (hg _ _ _).2 ?_⟩
    have := alternating_three_combo g u v w w (-1) 0
    rw [zero_smul, add_zero, zero_mul, add_zero, neg_one_smul] at this
    linarith
  · exact ⟨w, (hg _ _ _).2 hgt⟩

/-- Negating the third vector turns a positive frame into one of the opposite orientation. -/
theorem IsPositiveFrame.neg_neg_third {o : Orientation ℝ E (Fin (finrank ℝ E))}
    {h : finrank ℝ E = 3} {u v w : E} (hw : IsPositiveFrame o (![u, v, w] ∘ Fin.cast h)) :
    IsPositiveFrame (-o) (![u, v, -w] ∘ Fin.cast h) := by
  induction o using Module.Ray.ind with | h f hf => ?_
  rw [isPositiveFrame_rayOfNeZero] at hw
  rw [isPositiveFrame_neg_rayOfNeZero]
  have e := alternating_three_combo (f.domDomCongr (finCongr h)) u v w w (-1) 0
  rw [zero_smul, add_zero, zero_mul, add_zero, neg_one_smul] at e
  show (f.domDomCongr (finCongr h)) ![u, v, -w] < 0
  rw [e]
  have : (f.domDomCongr (finCongr h)) ![u, v, w] = f (![u, v, w] ∘ Fin.cast h) := rfl
  linarith

variable [IsManifold J ∞ M]

omit [IsManifold J ∞ M] in
/-- Periodic circles have one velocity at parameters that name one point. -/
theorem ComponentParam.IsSame.velocity_eq {circle : Fin c → ℝ → M} {arc : Fin a → ℝ → M}
    (hs : ∀ i, ContMDiff 𝓘(ℝ) J ∞ (circle i)) (hper : ∀ i, Periodic (circle i) 1)
    {p q : ComponentParam c a} (h : p.IsSame q) :
    p.velocity J circle arc = q.velocity J circle arc := by
  obtain ⟨i, s⟩ := p
  obtain ⟨j, t⟩ := q
  obtain ⟨rfl, h⟩ := h
  rcases i with i | i
  · obtain ⟨n, hn⟩ := h
    simp only at hn
    subst hn
    have e : (curveVelocity J ((circle i) ∘ fun r => r + (n : ℝ)) s : E) =
        (deriv (fun r => r + (n : ℝ)) s) • (curveVelocity J (circle i) (s + n) : E) :=
      curveVelocity_comp (((hs i) (s + n)).mdifferentiableAt (by simp)) (by fun_prop)
    have heq : (circle i) ∘ (fun r => r + (n : ℝ)) = circle i := funext fun r => by
      simpa using (hper i).int_mul n r
    rw [deriv_add_const, deriv_id'', one_smul, heq] at e
    exact e
  · simp only [Sum.elim_inr] at h
    subst h
    rfl

variable [FiniteDimensional ℝ E] [T2Space M]

namespace SingularProperLink

variable (S : SingularProperLink J M c a) (o : ManifoldOrientation J M)

/-- Deformations with a parameter for each double point: for parameters in a convex neighbourhood
`P` of zero they are proper immersions whose only coincidences are the double points with
parameter zero, where nothing moves; a change of parameter of rate `v` moves the branches apart
to the side of the sign of `v`. -/
structure IsSeparation (P : Set (S.doublePoints → ℝ))
    (F : Fin c ⊕ Fin a → (S.doublePoints → ℝ) × ℝ → M) : Prop where
  mem_nhds : P ∈ 𝓝 0
  convex : Convex ℝ P
  smooth : ∀ k, ContMDiffOn 𝓘(ℝ, (S.doublePoints → ℝ) × ℝ) J ∞ (F k) (P ×ˢ componentDomain k)
  centre : ∀ p : ComponentParam c a, p.IsValid → F p.1 (0, p.2) = p.point S.circle S.arc
  ends : ∀ b ∈ P, ∀ i, ∀ t ∈ ({0, 1} : Set ℝ), F (Sum.inr i) (b, t) = S.arc i t
  immersion : ∀ b ∈ P, IsProperImmersionFamily J (fun i t => F (Sum.inl i) (b, t))
    fun i t => F (Sum.inr i) (b, t)
  coincide : ∀ b ∈ P, ∀ p q : ComponentParam c a, p.IsValid → q.IsValid →
    F p.1 (b, p.2) = F q.1 (b, q.2) → p.IsSame q ∨
      ∃ x : S.doublePoints, b x = 0 ∧ p.point S.circle S.arc = x ∧ q.point S.circle S.arc = x
  eventuallyEq : ∀ b ∈ P, ∀ (x : S.doublePoints) (p : ComponentParam c a), b x = 0 → p.IsValid →
    p.point S.circle S.arc = x →
      F p.1 (b, p.2) = x ∧ (fun t => F p.1 (b, t)) =ᶠ[𝓝[componentDomain p.1] p.2]
        p.curve S.circle S.arc
  positive : ∀ (b : ℝ → S.doublePoints → ℝ) (x : S.doublePoints) (v : ℝ), b 0 x = 0 →
    HasDerivAt (fun u => b u x) v 0 → v ≠ 0 → ∀ p q : ComponentParam c a, p.IsValid → q.IsValid →
      p.point S.circle S.arc = x → q.point S.circle S.arc = x → ¬p.IsSame q →
        ∃ h : finrank ℝ E = 3, IsPositiveFrame (if 0 < v then o.orient x else -o.orient x)
          (![p.velocity J S.circle S.arc, q.velocity J S.circle S.arc,
            velocityWithin J (fun u : ℝ => F p.1 (b u, p.2)) univ 0 -
              velocityWithin J (fun u : ℝ => F q.1 (b u, q.2)) univ 0] ∘ Fin.cast h)

variable {S}

open scoped Classical in
/-- Within a window the component is moved in the chart at the double point by the parameter
times the cutoff times a vector. -/
def windowMove (Q : S.doublePoints → Fin c ⊕ Fin a → Set ℝ)
    (β : S.doublePoints → Fin c ⊕ Fin a → ℝ → ℝ) (w : S.doublePoints → E) (k : Fin c ⊕ Fin a)
    (z : (S.doublePoints → ℝ) × ℝ) : M :=
  if h : ∃ x, z.2 ∈ Q x k then
    (extChartAt J (h.choose : M)).symm (extChartAt J (h.choose : M)
      (Sum.elim S.circle S.arc k z.2) + (z.1 h.choose * β h.choose k z.2) • w h.choose)
  else Sum.elim S.circle S.arc k z.2

namespace IsWindows

variable {p q : S.doublePoints → ComponentParam c a} {Q : S.doublePoints → Fin c ⊕ Fin a → Set ℝ}
  {β : S.doublePoints → Fin c ⊕ Fin a → ℝ → ℝ} (h : S.IsWindows p q Q β) (w : S.doublePoints → E)

include h

omit [IsManifold J ∞ M] [FiniteDimensional ℝ E] [T2Space M] in
/-- In the window of `x` only the parameter of `x` moves the component. -/
theorem windowMove_of_mem {x : S.doublePoints} {k : Fin c ⊕ Fin a} (b : S.doublePoints → ℝ)
    {t : ℝ} (ht : t ∈ componentDomain k) (hx : t ∈ Q x k) :
    windowMove Q β w k (b, t) = (extChartAt J (x : M)).symm
      (extChartAt J (x : M) (Sum.elim S.circle S.arc k t) + (b x * β x k t) • w x) := by
  have he : ∃ x, (b, t).2 ∈ Q x k := ⟨x, hx⟩
  have e : he.choose = x := (h.window x k t ht hx).2.2 _ (Or.inl he.choose_spec)
  rw [windowMove, dif_pos he, e]

omit h [IsManifold J ∞ M] [FiniteDimensional ℝ E] [T2Space M] in
/-- Outside the windows nothing moves. -/
theorem windowMove_of_forall_notMem {k : Fin c ⊕ Fin a} (b : S.doublePoints → ℝ) {t : ℝ}
    (ht : ∀ x, t ∉ Q x k) : windowMove Q β w k (b, t) = Sum.elim S.circle S.arc k t := by
  rw [windowMove, dif_neg fun ⟨x, hx⟩ => ht x hx]

omit [IsManifold J ∞ M] [FiniteDimensional ℝ E] [T2Space M] in
/-- Where the products of parameters and cutoffs vanish nothing moves. -/
theorem windowMove_still {k : Fin c ⊕ Fin a} (b : S.doublePoints → ℝ) {t : ℝ}
    (ht : t ∈ componentDomain k) (hz : ∀ x, t ∈ Q x k → b x * β x k t = 0) :
    windowMove Q β w k (b, t) = Sum.elim S.circle S.arc k t := by
  by_cases hx : ∃ x, t ∈ Q x k
  · obtain ⟨x, hx⟩ := hx
    rw [h.windowMove_of_mem w b ht hx, hz x hx, zero_smul, add_zero,
      (extChartAt J (x : M)).left_inv (h.window x k t ht hx).2.1]
  · exact windowMove_of_forall_notMem w b fun x h' => hx ⟨x, h'⟩

omit [IsManifold J ∞ M] [FiniteDimensional ℝ E] [T2Space M] in
/-- At a double point with parameter zero nothing moves. -/
theorem windowMove_doublePoint {x : S.doublePoints} (b : S.doublePoints → ℝ) (hb : b x = 0)
    {s : ComponentParam c a} (hs : s.IsValid) (hsx : s.point S.circle S.arc = x) :
    windowMove Q β w s.1 (b, s.2) = x := by
  have ht := ComponentParam.isValid_iff.1 hs
  refine (h.windowMove_still w b ht fun y hy => ?_).trans hsx
  rw [← (h.window y s.1 s.2 ht hy).2.2 x (Or.inr hsx), hb, zero_mul]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The component in the chart, moved, depends smoothly on the parameters. -/
theorem contMDiffWithinAt_shifted {x : S.doublePoints} {k : Fin c ⊕ Fin a}
    {z : (S.doublePoints → ℝ) × ℝ} (hz : z.2 ∈ componentDomain k)
    (hsrc : Sum.elim S.circle S.arc k z.2 ∈ (extChartAt J (x : M)).source) :
    ContMDiffWithinAt 𝓘(ℝ, (S.doublePoints → ℝ) × ℝ) 𝓘(ℝ, E) ∞
      (fun y : (S.doublePoints → ℝ) × ℝ => extChartAt J (x : M) (Sum.elim S.circle S.arc k y.2) +
        (y.1 x * β x k y.2) • w x) (univ ×ˢ componentDomain k) z := by
  have hγ : ContMDiffWithinAt 𝓘(ℝ, (S.doublePoints → ℝ) × ℝ) J ∞
      (fun y : (S.doublePoints → ℝ) × ℝ => Sum.elim S.circle S.arc k y.2)
      (univ ×ˢ componentDomain k) z :=
    ((S.contMDiffOn_component k) z.2 hz).comp z
      (contDiff_snd (E := S.doublePoints → ℝ)).contMDiff.contMDiffAt.contMDiffWithinAt
      fun y hy => hy.2
  have hsrc' : Sum.elim S.circle S.arc k z.2 ∈ (chartAt H (x : M)).source := by
    simpa only [extChartAt_source] using hsrc
  have h1 := (contMDiffAt_extChartAt' (I := J) (n := ∞) (x := (x : M)) hsrc'
    ).comp_contMDiffWithinAt z hγ
  have h2 : ContDiff ℝ ∞ fun y : (S.doublePoints → ℝ) × ℝ => (y.1 x * β x k y.2) • w x :=
    (((contDiff_apply ℝ ℝ x).comp contDiff_fst).mul
      ((h.contDiff x k).comp contDiff_snd)).smul contDiff_const
  exact h1.add h2.contMDiff.contMDiffAt.contMDiffWithinAt

omit h in
/-- The parameters at which the moved component stays in the interior of the charts. -/
def moveDomain (S : SingularProperLink J M c a) (Q : S.doublePoints → Fin c ⊕ Fin a → Set ℝ)
    (β : S.doublePoints → Fin c ⊕ Fin a → ℝ → ℝ) (w : S.doublePoints → E) (k : Fin c ⊕ Fin a) :
    Set ((S.doublePoints → ℝ) × ℝ) :=
  {z | z.2 ∈ componentDomain k → ∀ x, z.2 ∈ Q x k →
    extChartAt J (x : M) (Sum.elim S.circle S.arc k z.2) + (z.1 x * β x k z.2) • w x ∈
      interior (extChartAt J (x : M)).target}

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Moving within the windows is smooth. -/
theorem contMDiffOn_windowMove (k : Fin c ⊕ Fin a) :
    ContMDiffOn 𝓘(ℝ, (S.doublePoints → ℝ) × ℝ) J ∞ (windowMove Q β w k)
      (moveDomain S Q β w k ∩ univ ×ˢ componentDomain k) := by
  rintro ⟨b, t⟩ ⟨hz, -, ht⟩
  have hγ : ContMDiffWithinAt 𝓘(ℝ, (S.doublePoints → ℝ) × ℝ) J ∞
      (fun y : (S.doublePoints → ℝ) × ℝ => Sum.elim S.circle S.arc k y.2)
      (moveDomain S Q β w k ∩ univ ×ˢ componentDomain k) (b, t) :=
    ((S.contMDiffOn_component k) t ht).comp (b, t)
      contDiff_snd.contMDiff.contMDiffAt.contMDiffWithinAt fun y hy => hy.2.2
  have hout : ∀ y : S.doublePoints, t ∉ Q y k →
      ∀ᶠ z : (S.doublePoints → ℝ) × ℝ in 𝓝 (b, t), z.2 ∉ Q y k := fun y hy =>
    continuous_snd.continuousAt.eventually_mem
      ((h.isClosed y k).isOpen_compl.mem_nhds (show (b, t).2 ∈ (Q y k)ᶜ from hy))
  by_cases hx : ∃ x, t ∈ Q x k
  · obtain ⟨x, hx⟩ := hx
    have hsrc := (h.window x k t ht hx).2.1
    have hi := hz ht x hx
    have hm := (h.contMDiffWithinAt_shifted w (z := (b, t)) ht hsrc).mono
      (inter_subset_right : moveDomain S Q β w k ∩ univ ×ˢ componentDomain k ⊆ _)
    have hpre := (hm.continuousWithinAt.eventually (isOpen_interior.mem_nhds hi)).mono
      fun y hy => interior_subset hy
    refine ((ContMDiffWithinAt.comp' (b, t) ((contMDiffOn_extChartAt_symm (n := ∞) (x : M)) _
      (interior_subset hi)) hm).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin hpre)).congr_of_eventuallyEq ?_ (h.windowMove_of_mem w b ht hx)
    have hev : ∀ᶠ z : (S.doublePoints → ℝ) × ℝ in 𝓝 (b, t), ∀ y, y ≠ x → z.2 ∉ Q y k :=
      eventually_all.2 fun y => by
        by_cases hy : y = x
        · exact Eventually.of_forall fun _ h' => absurd hy h'
        · exact (hout y fun h' => hy ((h.window x k t ht hx).2.2 y (Or.inl h'))).mono
            fun _ h' _ => h'
    filter_upwards [self_mem_nhdsWithin, hev.filter_mono nhdsWithin_le_nhds,
      hγ.continuousWithinAt.eventually ((isOpen_extChartAt_source (I := J) (x : M)).mem_nhds hsrc)]
      with z hzm hzq hzs
    by_cases hzx : z.2 ∈ Q x k
    · exact h.windowMove_of_mem w z.1 hzm.2.2 hzx
    · rw [show z = (z.1, z.2) from rfl, windowMove_of_forall_notMem w z.1 fun y => by
        by_cases hy : y = x
        · exact hy ▸ hzx
        · exact hzq y hy]
      simp only [comp_apply, h.eq_zero x k z.2 hzx, mul_zero, zero_smul, add_zero]
      exact ((extChartAt J (x : M)).left_inv hzs).symm
  · refine hγ.congr_of_eventuallyEq ?_ (windowMove_of_forall_notMem w b fun x h' => hx ⟨x, h'⟩)
    filter_upwards [(eventually_all.2 fun y => hout y fun h' => hx ⟨y, h'⟩).filter_mono
      nhdsWithin_le_nhds] with z hz
    exact windowMove_of_forall_notMem w z.1 hz

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- For small parameters the windows give a deformation. -/
theorem exists_isDeformation : ∃ δ > 0, IsImmersionDeformation J S.circle S.arc (moveDomain S Q β w)
    (Metric.closedBall 0 δ) 0 (windowMove Q β w) := by
  have hS := S.isProperImmersionFamily
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hopen : ∀ k, IsOpen (moveDomain S Q β w k) := by
    intro k
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    by_cases hzd : z.2 ∈ componentDomain k
    swap
    · filter_upwards [continuous_snd.continuousAt.eventually_mem
        ((isClosed_componentDomain k).isOpen_compl.mem_nhds hzd)] with y hy h'
      exact absurd h' hy
    filter_upwards [eventually_all.2 fun x : S.doublePoints =>
      (show ∀ᶠ y : (S.doublePoints → ℝ) × ℝ in 𝓝 z, y.2 ∈ componentDomain k → y.2 ∈ Q x k →
        extChartAt J (x : M) (Sum.elim S.circle S.arc k y.2) + (y.1 x * β x k y.2) • w x ∈
          interior (extChartAt J (x : M)).target from by
        by_cases hx : z.2 ∈ Q x k
        · have hc := (h.contMDiffWithinAt_shifted w hzd
            (h.window x k z.2 hzd hx).2.1).continuousWithinAt.eventually
            (isOpen_interior.mem_nhds (hz hzd x hx))
          filter_upwards [eventually_nhdsWithin_iff.1 hc] with y hy hd _ using hy ⟨mem_univ _, hd⟩
        · filter_upwards [continuous_snd.continuousAt.eventually_mem
            ((h.isClosed x k).isOpen_compl.mem_nhds hx)] with y hy _ h'
          exact absurd h' hy)] with y hy hd x hx using hy x hd hx
  have hmem : ∀ k, ∀ t ∈ componentDomain k,
      ((0 : S.doublePoints → ℝ), t) ∈ moveDomain S Q β w k := by
    intro k t ht _ x hx
    obtain ⟨hi, hsrc, -⟩ := h.window x k t ht hx
    rw [J.isInteriorPoint_iff_of_mem_atlas hn (chart_mem_atlas H (x : M))
      (by simpa only [extChartAt_source] using hsrc)] at hi
    simpa [extChartAt] using hi
  have h1 : ∀ᶠ b in 𝓝 (0 : S.doublePoints → ℝ), ∀ k, ∀ t ∈ Icc (0 : ℝ) 1,
      t ∈ componentDomain k → (b, t) ∈ moveDomain S Q β w k := eventually_all.2 fun k =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => by
      by_cases ht : t ∈ componentDomain k
      · filter_upwards [(hopen k).mem_nhds (hmem k t ht)] with z hz _ using hz
      · filter_upwards [continuous_snd.continuousAt.eventually_mem
          ((isClosed_componentDomain k).isOpen_compl.mem_nhds ht)] with z hz h'
        exact absurd h' hz
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 h1
  have hper : ∀ x i (n : ℤ) (t : ℝ), (t - n ∈ Q x (Sum.inl i) ↔ t ∈ Q x (Sum.inl i)) ∧
      β x (Sum.inl i) (t - n) = β x (Sum.inl i) t := by
    intro x i n t
    have e1 : Periodic (fun t => t ∈ Q x (Sum.inl i)) 1 := fun t =>
      propext (h.periodic x i t).1
    have e2 : Periodic (β x (Sum.inl i)) 1 := fun t => (h.periodic x i t).2
    refine ⟨Iff.of_eq ?_, ?_⟩
    · simpa using e1.sub_int_mul_eq n (x := t)
    · simpa using e2.sub_int_mul_eq n (x := t)
  refine ⟨η / 2, half_pos hη, hopen, hmem, fun k b hb t ht => ?_, h.contMDiffOn_windowMove w,
    fun i b _ t => ?_, fun r hr => ?_, fun b hb r hr => ?_, fun b _ i t ht => ?_⟩
  · have hbd : dist b 0 < η := lt_of_le_of_lt (Metric.mem_closedBall.1 hb) (half_lt_self hη)
    rcases k with i | i
    · intro _ x hx
      have h' := hη' hbd (Sum.inl i) (t - ⌊t⌋)
        ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ (mem_univ _) (mem_univ _) x
        ((hper x i ⌊t⌋ t).1.2 hx)
      have hg : S.circle i (t - ⌊t⌋) = S.circle i t := by
        simpa using (hS.circle_periodic i).sub_int_mul_eq ⌊t⌋ (x := t)
      simpa only [Sum.elim_inl, hg, (hper x i ⌊t⌋ t).2] using h'
    · exact hη' hbd (Sum.inr i) t ht ht
  · show windowMove Q β w (Sum.inl i) (b, t + 1) = windowMove Q β w (Sum.inl i) (b, t)
    by_cases hx : ∃ x, t ∈ Q x (Sum.inl i)
    · obtain ⟨x, hx⟩ := hx
      rw [h.windowMove_of_mem w b (mem_univ _) ((h.periodic x i t).1.2 hx),
        h.windowMove_of_mem w b (mem_univ _) hx, (h.periodic x i t).2]
      simp only [Sum.elim_inl, hS.circle_periodic i t]
    · rw [windowMove_of_forall_notMem w b fun x h' => hx ⟨x, (h.periodic x i t).1.1 h'⟩,
        windowMove_of_forall_notMem w b fun x h' => hx ⟨x, h'⟩]
      exact hS.circle_periodic i t
  · exact h.windowMove_still w _ (ComponentParam.isValid_iff.1 hr) fun x _ => zero_mul _
  · have ht := ComponentParam.isValid_iff.1 hr
    by_cases hx : ∃ x, r.2 ∈ Q x r.1
    · obtain ⟨x, hx⟩ := hx
      refine iff_of_false ?_ ((J.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (h.window x _ _ ht hx).1)
      rw [h.windowMove_of_mem w b ht hx, ← J.isInteriorPoint_iff_not_isBoundaryPoint]
      have hbd : dist b 0 < η := lt_of_le_of_lt (Metric.mem_closedBall.1 hb) (half_lt_self hη)
      obtain ⟨r', hr', hrI, hs⟩ := ComponentParam.exists_isSame_mem_Icc hr
      obtain ⟨rk, rt⟩ := r
      obtain ⟨rk', rt'⟩ := r'
      obtain ⟨hkk, hs⟩ := hs
      simp only at hkk hs
      subst hkk
      have hi : extChartAt J (x : M) (Sum.elim S.circle S.arc rk rt) +
          (b x * β x rk rt) • w x ∈ interior (extChartAt J (x : M)).target := by
        have ht' := ComponentParam.isValid_iff.1 hr'
        rcases rk with i | i
        · obtain ⟨n, rfl⟩ := hs
          have e := hper x i n (rt + n)
          rw [add_sub_cancel_right] at e
          have hg : S.circle i (rt + n) = S.circle i rt := by
            simpa using (hS.circle_periodic i).int_mul n rt
          have h' := hη' hbd (Sum.inl i) (rt + n) hrI ht' ht' x (e.1.1 hx)
          simpa only [Sum.elim_inl, hg, ← e.2] using h'
        · simp only [Sum.elim_inr] at hs
          subst hs
          exact hη' hbd (Sum.inr i) rt' hrI ht' ht' x hx
      have hmem' := (extChartAt J (x : M)).map_target (interior_subset hi)
      rw [J.isInteriorPoint_iff_of_mem_atlas hn (chart_mem_atlas H (x : M))
        (by simpa only [extChartAt_source] using hmem')]
      show (extChartAt J (x : M)) ((extChartAt J (x : M)).symm _) ∈
        interior (extChartAt J (x : M)).target
      rw [(extChartAt J (x : M)).right_inv (interior_subset hi)]
      exact hi
    · rw [show windowMove Q β w r.1 (b, r.2) = Sum.elim S.circle S.arc r.1 r.2 from
        windowMove_of_forall_notMem w b fun x h' => hx ⟨x, h'⟩]
      exact Iff.rfl
  · refine windowMove_of_forall_notMem w b fun x hx => ?_
    have hI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    exact (J.isInteriorPoint_iff_not_isBoundaryPoint _).1 (h.window x (Sum.inr i) t hI hx).1
      ((hS.arc_boundary i t hI).2 ht)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The rate at which a branch leaves a double point: the rate of its parameter times the cutoff,
along the vector. -/
theorem velocityWithin_windowMove (b : ℝ → S.doublePoints → ℝ) (x : S.doublePoints) (v : ℝ)
    (hb : b 0 x = 0) (hbd : HasDerivAt (fun u => b u x) v 0) {s : ComponentParam c a}
    (hs : s.IsValid) (hsx : s.point S.circle S.arc = x) :
    velocityWithin J (fun u : ℝ => windowMove Q β w s.1 (b u, s.2)) univ 0 =
      (v * β x s.1 s.2) • w x := by
  have ht := ComponentParam.isValid_iff.1 hs
  by_cases hx : s.2 ∈ Q x s.1
  swap
  · have e : (fun u : ℝ => windowMove Q β w s.1 (b u, s.2)) =
        fun _ => Sum.elim S.circle S.arc s.1 s.2 := funext fun u =>
      windowMove_of_forall_notMem w (b u) fun y hy =>
        hx (((h.window y s.1 s.2 ht hy).2.2 x (Or.inr hsx)).symm ▸ hy)
    rw [e, h.eq_zero x s.1 s.2 hx, mul_zero, zero_smul]
    show (mfderivWithin 𝓘(ℝ) J (fun _ : ℝ => Sum.elim S.circle S.arc s.1 s.2) univ 0 (1 : ℝ) : E)
      = 0
    rw [mfderivWithin_univ, mfderiv_const]
    rfl
  set φ := extChartAt J (x : M)
  set β₀ := β x s.1 s.2
  have e : (fun u : ℝ => windowMove Q β w s.1 (b u, s.2)) =
      fun u => φ.symm (φ (x : M) + (b u x * β₀) • w x) := funext fun u => by
    rw [h.windowMove_of_mem w (b u) ht hx]
    exact congrArg (fun y => φ.symm (φ y + (b u x * β₀) • w x)) hsx
  have hint : φ (x : M) ∈ interior φ.target := by
    obtain ⟨hi, hsrc, -⟩ := h.window x s.1 s.2 ht hx
    rw [show Sum.elim S.circle S.arc s.1 s.2 = (x : M) from hsx] at hi hsrc
    rw [J.isInteriorPoint_iff_of_mem_atlas (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
      (chart_mem_atlas H (x : M)) (mem_chart_source H _)] at hi
    exact hi
  have hint0 : φ (x : M) + (b 0 x * β₀) • w x ∈ interior φ.target := by
    rw [hb, zero_mul, zero_smul, add_zero]
    exact hint
  have hL : HasDerivAt (fun u => φ (x : M) + (b u x * β₀) • w x) ((v * β₀) • w x) 0 :=
    ((hbd.mul_const _).smul_const (w x)).const_add _
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), φ (x : M) + (b u x * β₀) • w x ∈ interior φ.target :=
    hL.continuousAt.eventually_mem (isOpen_interior.mem_nhds hint0)
  have hm : MDifferentiableWithinAt 𝓘(ℝ) J
      (fun u : ℝ => φ.symm (φ (x : M) + (b u x * β₀) • w x)) univ 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) J ∞ φ.symm (φ (x : M) + (b 0 x * β₀) • w x) :=
      (contMDiffOn_extChartAt_symm (n := ∞) (x : M)).contMDiffAt
        (mem_interior_iff_mem_nhds.1 hint0)
    exact ((h1.mdifferentiableAt (by simp)).comp (0 : ℝ)
      hL.differentiableAt.mdifferentiableAt).mdifferentiableWithinAt
  rw [e]
  have h2 := hasDerivWithinAt_extChartAt_self hm
  simp only [φ, hb, zero_mul, zero_smul, add_zero,
    (extChartAt J (x : M)).left_inv (mem_extChartAt_source (I := J) (x : M))] at h2
  refine uniqueDiffWithinAt_univ.eq_deriv univ h2 (hL.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_)
  · filter_upwards [nhdsWithin_le_nhds hev] with u hu
    exact φ.right_inv (interior_subset hu)
  · exact φ.right_inv (interior_subset hint0)

variable {o}

omit [T2Space M] in
/-- With vectors that complete the velocities to positive frames, a change of the parameter of a
double point moves the branches apart to the side of the sign of its rate. -/
theorem isPositiveFrame_windowMove (hdim : finrank ℝ E = 3)
    (hw : ∀ x : S.doublePoints, IsPositiveFrame (o.orient (x : M))
      (![(p x).velocity J S.circle S.arc, (q x).velocity J S.circle S.arc, w x] ∘ Fin.cast hdim))
    (b : ℝ → S.doublePoints → ℝ) (x : S.doublePoints) (v : ℝ) (hb : b 0 x = 0)
    (hbd : HasDerivAt (fun u => b u x) v 0) (hv : v ≠ 0) (s s' : ComponentParam c a)
    (hs : s.IsValid) (hs' : s'.IsValid) (esx : s.point S.circle S.arc = x)
    (esx' : s'.point S.circle S.arc = x) (hne : ¬s.IsSame s') :
    IsPositiveFrame (if 0 < v then o.orient x else -o.orient x)
      (![s.velocity J S.circle S.arc, s'.velocity J S.circle S.arc,
        velocityWithin J (fun u : ℝ => windowMove Q β w s.1 (b u, s.2)) univ 0 -
          velocityWithin J (fun u : ℝ => windowMove Q β w s'.1 (b u, s'.2)) univ 0] ∘
        Fin.cast hdim) := by
  have hS := S.isProperImmersionFamily
  obtain ⟨hp, hq, hpq, hpx, hqx⟩ := h.branches x
  have hcls : ∀ r : ComponentParam c a, r.IsValid → r.point S.circle S.arc = x →
      (p x).IsSame r ∨ (q x).IsSame r := fun r hr erx => by
    rcases S.eq_or_eq (p x) (q x) r hp hq hr (hpx.trans hqx.symm) (hpx.trans erx.symm)
      with e | e | e
    · exact absurd e hpq
    · exact Or.inl e
    · exact Or.inr e
  have hbase : IsPositiveFrame (if 0 < v then o.orient x else -o.orient x)
      (![(p x).velocity J S.circle S.arc, (q x).velocity J S.circle S.arc, v • w x] ∘
        Fin.cast hdim) := by
    rcases lt_or_gt_of_ne hv with h' | h'
    · rw [if_neg (not_lt.2 h'.le)]
      have := ((hw x).smul_third (neg_pos.2 h')).neg_neg_third
      rwa [neg_smul, neg_neg] at this
    · rw [if_pos h']
      exact (hw x).smul_third h'
  rw [h.velocityWithin_windowMove w b x v hb hbd hs esx,
    h.velocityWithin_windowMove w b x v hb hbd hs' esx']
  rcases hcls s hs esx with e | e <;> rcases hcls s' hs' esx' with e' | e'
  · exact absurd (e.symm.trans e') hne
  · rw [(h.eq_one x s hs e).2, h.eq_zero x _ _ (h.eq_empty x s' hs' e'), mul_one, mul_zero,
      zero_smul, sub_zero, ← e.velocity_eq hS.circle_smooth hS.circle_periodic,
      ← e'.velocity_eq hS.circle_smooth hS.circle_periodic]
    exact hbase
  · rw [(h.eq_one x s' hs' e').2, h.eq_zero x _ _ (h.eq_empty x s hs e), mul_one, mul_zero,
      zero_smul, zero_sub, ← e.velocity_eq hS.circle_smooth hS.circle_periodic,
      ← e'.velocity_eq hS.circle_smooth hS.circle_periodic]
    exact hbase.swap_neg
  · exact absurd (e.symm.trans e') hne

omit h in
/-- The coordinate functional of a double point on the parameters. -/
def parameterAt (S : SingularProperLink J M c a) (x : S.doublePoints) :
    (S.doublePoints → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj x

/-- Small parameters give proper immersions whose coincidences are double points with parameter
zero. -/
theorem eventually_windowMove (hdim : finrank ℝ E = 3)
    (hw : ∀ x : S.doublePoints, IsPositiveFrame (o.orient (x : M))
      (![(p x).velocity J S.circle S.arc, (q x).velocity J S.circle S.arc, w x] ∘ Fin.cast hdim))
    {P : Set (S.doublePoints → ℝ)}
    (hdef : IsImmersionDeformation J S.circle S.arc (moveDomain S Q β w) P 0 (windowMove Q β w)) :
    ∀ᶠ b in 𝓝[P] 0, IsProperImmersionFamily J (fun i t => windowMove Q β w (Sum.inl i) (b, t))
        (fun i t => windowMove Q β w (Sum.inr i) (b, t)) ∧
      ∀ r r' : ComponentParam c a, r.IsValid → r'.IsValid →
        windowMove Q β w r.1 (b, r.2) = windowMove Q β w r'.1 (b, r'.2) → r.IsSame r' ∨
          ∃ x : S.doublePoints, b x = 0 ∧ r.point S.circle S.arc = x ∧
            r'.point S.circle S.arc = x := by
  classical
  refine (hdef.eventually_isProperImmersionFamily S.isProperImmersionFamily).and
    (hdef.eventually_isSame_or_doublePoint (S := S) (parameterAt S)
      (fun x => Pi.single x (1 : ℝ)) ?_ ?_ ?_ ?_)
  · intro x
    exact Pi.single_eq_same x 1
  · intro x
    rfl
  · intro x s s' hs hs' esx esx' _
    exact Eventually.of_forall fun b hb => (h.windowMove_doublePoint w b hb hs esx).trans
      (h.windowMove_doublePoint w b hb hs' esx').symm
  · intro x s s' hs hs' esx esx' hne
    have h0 : (0 + (0 : ℝ) • Pi.single x (1 : ℝ) : S.doublePoints → ℝ) x = 0 := by simp
    have h1 : HasDerivAt
        (fun u : ℝ => (0 + u • Pi.single x (1 : ℝ) : S.doublePoints → ℝ) x) 1 0 := by
      refine (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      simp
    have hf := h.isPositiveFrame_windowMove w hdim hw
      (fun u => 0 + u • Pi.single x (1 : ℝ)) x 1 h0 h1 one_ne_zero s s' hs hs' esx esx' hne
    exact IsPositiveFrame.linearIndependent_three hf

end IsWindows

variable (S)

/-- The branches of a singular link in a three-manifold can be pushed apart independently at the
double points. -/
theorem exists_separation (hdim : finrank ℝ E = 3) : ∃ P F, S.IsSeparation o P F := by
  classical
  have hS := S.isProperImmersionFamily
  obtain ⟨p, q, Q, β, h⟩ := S.exists_windows
  choose w hw using fun x : S.doublePoints => exists_isPositiveFrame_third (o.orient x) hdim
    (S.transverse _ _ (h.branches x).1 (h.branches x).2.1
      ((h.branches x).2.2.2.1.trans (h.branches x).2.2.2.2.symm) (h.branches x).2.2.1)
  obtain ⟨δ₀, hδ₀, hdef⟩ := h.exists_isDeformation w
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.1 (h.eventually_windowMove w hdim hw hdef)
  have hP : Metric.closedBall (0 : S.doublePoints → ℝ) (min δ₀ (δ / 2)) ⊆
      Metric.closedBall 0 δ₀ := Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hP' : ∀ b ∈ Metric.closedBall (0 : S.doublePoints → ℝ) (min δ₀ (δ / 2)),
      b ∈ Metric.ball 0 δ ∩ Metric.closedBall 0 δ₀ := fun b hb =>
    ⟨lt_of_le_of_lt ((Metric.mem_closedBall.1 hb).trans (min_le_right _ _)) (half_lt_self hδ),
      hP hb⟩
  refine ⟨_, windowMove Q β w, Metric.closedBall_mem_nhds _ (lt_min hδ₀ (half_pos hδ)),
    convex_closedBall _ _,
    fun k => (hdef.smooth k).mono fun z hz =>
      ⟨hdef.subset k z.1 (hP hz.1) z.2 hz.2, mem_univ _, hz.2⟩,
    hdef.centre, fun b hb => hdef.ends b (hP hb), fun b hb => (hδ' (hP' b hb)).1,
    fun b hb => (hδ' (hP' b hb)).2, fun b hb x s hbx hs hsx =>
      ⟨h.windowMove_doublePoint w b hbx hs hsx, ?_⟩,
    fun b x v hb hbd hv s s' hs hs' esx esx' hne =>
      ⟨hdim, h.isPositiveFrame_windowMove w hdim hw b x v hb hbd hv s s' hs hs' esx esx' hne⟩⟩
  have ht := ComponentParam.isValid_iff.1 hs
  have hev : ∀ᶠ t in 𝓝[componentDomain s.1] s.2, ∀ y, t ∈ Q y s.1 → y = x :=
    eventually_all.2 fun y => by
      by_cases hy : s.2 ∈ Q y s.1
      · exact Eventually.of_forall fun _ _ => ((h.window y s.1 s.2 ht hy).2.2 x (Or.inr hsx)).symm
      · filter_upwards [nhdsWithin_le_nhds ((h.isClosed y s.1).isOpen_compl.mem_nhds hy)]
          with t ht' h'
        exact absurd h' ht'
  filter_upwards [hev, self_mem_nhdsWithin] with t ht' htd
  exact h.windowMove_still w b htd fun y hy => by rw [ht' y hy, hbx, zero_mul]

end SingularProperLink

end Canon
