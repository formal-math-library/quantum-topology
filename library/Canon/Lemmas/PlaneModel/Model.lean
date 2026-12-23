/-
Two functions that separate the points of a compact Riemann surface make it the smooth model of a
plane curve.
-/
import Canon.Lemmas.PlaneModel.Degree
import Canon.Lemmas.PlaneModel.Slice
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PrincipalParts
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Ramification
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Smooth models of plane curves

## Main result

* `PlaneModel.exists_bijOn`: two meromorphic functions on a compact connected Riemann surface that
  separate all but finitely many points, the second not constant, map it onto the zeros of an
  irreducible polynomial, one to one, up to finitely many points on both sides.
-/

noncomputable section

namespace PlaneModel

open Filter Set StableMappingClass.Moduli EynardOrantin MvPolynomial
open scoped Topology Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {l x : X → ℂ}

/-- A function in normal form has positive order less its value, where it has no pole. -/
theorem order_sub_pos_iff {p : X} {w : ℂ}
    (hx : MeromorphicNFAt (x ∘ (chartAt ℂ p).symm) (chartAt ℂ p p))
    (h0 : 0 ≤ RiemannSurface.order x p) :
    0 < RiemannSurface.order (fun q => x q - w) p ↔ x p = w := by
  have ha : AnalyticAt ℂ ((fun q => x q - w) ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) :=
    (hx.meromorphicOrderAt_nonneg_iff_analyticAt.1 h0).sub analyticAt_const
  have h1 : analyticOrderAt ((fun q => x q - w) ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ≠ 0 ↔
      x p = w := by
    rw [ha.analyticOrderAt_ne_zero, Function.comp_apply,
      (chartAt ℂ p).left_inv (mem_chart_source ℂ p), sub_eq_zero]
  rw [← h1, RiemannSurface.order, ha.meromorphicOrderAt_eq]
  generalize analyticOrderAt ((fun q => x q - w) ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) = n
  cases n with
  | top => simp
  | coe n => simp [Nat.pos_iff_ne_zero]

/-- A function less a constant is zero or has a pole where the function takes this value. -/
theorem order_sub_ne_zero {p : X} (hx : MeromorphicNFAt (x ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)) :
    RiemannSurface.order (fun q => x q - x p) p ≠ 0 := by
  by_cases h : RiemannSurface.order x p < 0
  · rw [order_sub_const_of_neg _ h]
    exact h.ne
  · exact ((order_sub_pos_iff hx (not_lt.1 h)).2 rfl).ne'

variable [CompactSpace X]

/-- The fibres of a function that is not constant are finite. -/
theorem finite_fibre (hx : ∀ p, MeromorphicNFAt (x ∘ (chartAt ℂ p).symm) (chartAt ℂ p p))
    (hne : ∀ w p, RiemannSurface.order (fun q => x q - w) p ≠ ⊤) (w : ℂ) :
    {p | x p = w}.Finite := by
  have hms : RiemannSurface.MeromorphicOn (fun q => x q - w) univ := fun q _ =>
    (hx q).meromorphicAt.sub (MeromorphicAt.const w _)
  refine (finite_setOf_order_ne_zero hms (hne w)).subset fun p hp => ?_
  obtain rfl : x p = w := hp
  exact order_sub_ne_zero (hx p)

/-- A fibre without poles and critical points has as many points as there are poles. -/
theorem ncard_fibre (hx : ∀ p, MeromorphicNFAt (x ∘ (chartAt ℂ p).symm) (chartAt ℂ p p))
    (hne : ∀ w p, RiemannSurface.order (fun q => x q - w) p ≠ ⊤) {w : ℂ}
    (hw : ∀ p, x p = w → RiemannSurface.order (fun q => x q - x p) p = 1) :
    {p | x p = w}.ncard = poleNumber x := by
  classical
  have hfin := finite_fibre hx hne w
  have h1 := finsum_max_order (fun p _ => (hx p).meromorphicAt) (hne w)
  have h2 : ∀ p, max 0 (RiemannSurface.order (fun q => x q - w) p).untop₀ =
      if p ∈ hfin.toFinset then 1 else 0 := fun p => by
    split_ifs with hp
    · obtain rfl : x p = w := hfin.mem_toFinset.1 hp
      rw [hw p rfl]
      rfl
    · refine max_eq_left ?_
      by_cases h : RiemannSurface.order x p < 0
      · rw [order_sub_const_of_neg _ h]
        obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 h.ne_top
        rw [← hm] at h ⊢
        exact le_of_lt (by exact_mod_cast h)
      · have h3 := (order_sub_pos_iff (w := w) (hx p) (not_lt.1 h)).not.2
          fun h => hp (hfin.mem_toFinset.2 h)
        obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (hne w p)
        rw [← hm] at h3 ⊢
        exact not_lt.1 (by exact_mod_cast h3)
  rw [finsum_congr h2, finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun p hp => by
    by_contra h
    exact hp (if_neg h), Finset.sum_congr rfl fun p hp => if_pos hp, Finset.sum_const,
    nsmul_one] at h1
  rw [ncard_eq_toFinset_card _ hfin]
  exact_mod_cast h1

variable [ConnectedSpace X]

/-- The poles of a function are finitely many. -/
theorem finite_poles (hl : RiemannSurface.MeromorphicOn l univ) :
    {p | RiemannSurface.order l p < 0}.Finite := by
  by_cases h : ∃ p, RiemannSurface.order l p = ⊤
  · obtain ⟨p, hp⟩ := h
    refine finite_empty.subset fun q hq => ?_
    have h1 : RiemannSurface.order l q = ⊤ := order_eq_top_of_mem_connectedComponent hl hp
      (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
    exact absurd hq (by simp [h1])
  · push Not at h
    exact (finite_setOf_order_ne_zero hl h).subset fun p hp => (ne_of_lt hp)

/-- A function that is not constant has a pole. -/
theorem poleNumber_pos (hx : ∀ p, MeromorphicNFAt (x ∘ (chartAt ℂ p).symm) (chartAt ℂ p p))
    (hne : ∀ w p, RiemannSurface.order (fun q => x q - w) p ≠ ⊤) : 0 < poleNumber x := by
  have hm : RiemannSurface.MeromorphicOn x univ := fun p _ => (hx p).meromorphicAt
  by_contra h0
  obtain ⟨p⟩ := (inferInstance : Nonempty X)
  have h1 : 0 ≤ RiemannSurface.order x p := by
    have h2 := single_le_finsum p ((finite_setOf_order_ne_zero hm fun p => by
      simpa using hne 0 p).subset fun p hp h => hp (by simp [poleOrder, h]))
        (poleOrder_nonneg (x := x))
    rw [← coe_poleNumber] at h2
    by_contra hp
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (not_le.1 hp).ne_top
    rw [← hm] at hp
    have hm0 : m < 0 := by exact_mod_cast not_le.1 hp
    rw [poleOrder, ← hm, WithTop.untop₀_coe] at h2
    omega
  have hms : RiemannSurface.MeromorphicOn (fun q => x q - x p) univ := fun q hq =>
    (hm q hq).sub (MeromorphicAt.const (x p) _)
  have h3 := single_le_finsum p ((finite_setOf_order_ne_zero hms (hne _)).subset fun q hq h => hq
    (by simp [h])) fun q => le_max_left 0 (RiemannSurface.order (fun q => x q - x p) q).untop₀
  rw [finsum_max_order hm (hne _)] at h3
  have h4 := (order_sub_pos_iff (hx p) h1).2 rfl
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (hne (x p) p)
  rw [← hm] at h4
  have hm0 : 0 < m := by exact_mod_cast h4
  rw [← hm, WithTop.untop₀_coe] at h3
  omega

omit [CompactSpace X] in
/-- An irreducible equation of two functions, the second not constant, is not linear in the second
alone. -/
theorem slice_ne_zero (hl : RiemannSurface.MeromorphicOn l univ)
    (hx : RiemannSurface.MeromorphicOn x univ)
    (hne : ∀ w p, RiemannSurface.order (fun q => x q - w) p ≠ ⊤) {E : MvPolynomial (Fin 2) ℂ}
    (hE : Irreducible E) (hEp : ∀ p, RiemannSurface.order (evalPolynomial l x E) p = ⊤) (w : ℂ) :
    slice w E ≠ 0 := fun h => by
  obtain ⟨Q, rfl⟩ := dvd_of_slice_eq_zero h
  obtain ⟨p⟩ := (inferInstance : Nonempty X)
  have h1 : evalPolynomial l x (MvPolynomial.X 1 - C w) = fun q => x q - w := funext fun q => by
    simp [evalPolynomial]
  have hQ : IsUnit Q := (hE.isUnit_or_isUnit rfl).resolve_left fun hu => by
    have h2 := hu.map (eval ![0, w])
    simp at h2
  obtain ⟨a, ha, rfl⟩ := isUnit_iff_eq_C_of_isReduced.1 hQ
  have h3 := hEp p
  rw [order_mul hl hx, order_C ha.ne_zero, add_zero, h1] at h3
  exact hne w p h3

omit [CompactSpace X] [ConnectedSpace X] in
/-- An equation holds at each point where the functions have no poles. -/
theorem eval_eq_zero {p : X} (hl : MeromorphicNFAt (l ∘ (chartAt ℂ p).symm) (chartAt ℂ p p))
    (hx : MeromorphicNFAt (x ∘ (chartAt ℂ p).symm) (chartAt ℂ p p))
    (hlp : 0 ≤ RiemannSurface.order l p) (hxp : 0 ≤ RiemannSurface.order x p)
    {E : MvPolynomial (Fin 2) ℂ} (hE : RiemannSurface.order (evalPolynomial l x E) p = ⊤) :
    eval ![l p, x p] E = 0 := by
  have h1 : ContinuousAt (evalPolynomial l x E ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) := by
    refine (continuous_eval E).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
    fin_cases i
    exacts [(hl.meromorphicOrderAt_nonneg_iff_analyticAt.1 hlp).continuousAt,
      (hx.meromorphicOrderAt_nonneg_iff_analyticAt.1 hxp).continuousAt]
  have h2 := tendsto_nhds_unique
    (h1.tendsto.mono_left (nhdsWithin_le_nhds (s := {chartAt ℂ p p}ᶜ)))
    (tendsto_const_nhds.congr' ((meromorphicOrderAt_eq_top_iff.1 hE).mono fun w hw => hw.symm))
  rwa [Function.comp_apply, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)] at h2

/-- **The smooth model of a plane curve.**  Two meromorphic functions on a compact connected Riemann
surface, the second not constant, that separate all but finitely many points map it onto the zeros
of an irreducible polynomial, one to one, up to finitely many points on both sides.  The second is
not constant on these zeros. -/
theorem exists_bijOn (hl : ∀ p, MeromorphicNFAt (l ∘ (chartAt ℂ p).symm) (chartAt ℂ p p))
    (hx : ∀ p, MeromorphicNFAt (x ∘ (chartAt ℂ p).symm) (chartAt ℂ p p))
    (hne : ∀ w p, RiemannSurface.order (fun q => x q - w) p ≠ ⊤)
    (hinj : ∃ s : Set X, s.Finite ∧ InjOn (fun p => (l p, x p)) sᶜ) :
    ∃ E : MvPolynomial (Fin 2) ℂ, Irreducible E ∧ (∀ w, slice w E ≠ 0) ∧
      ∃ (s : Set X) (t : Set (Fin 2 → ℂ)), s.Finite ∧ t.Finite ∧
        BijOn (fun p => ![l p, x p]) sᶜ ({z | eval z E = 0} \ t) := by
  classical
  have hlm : RiemannSurface.MeromorphicOn l univ := fun p _ => (hl p).meromorphicAt
  have hxm : RiemannSurface.MeromorphicOn x univ := fun p _ => (hx p).meromorphicAt
  obtain ⟨E, hE, hEd, hEp⟩ := exists_irreducible_degreeOf_le hlm hxm hne (poleNumber_pos hx hne)
  have hE0 := slice_ne_zero hlm hxm hne hE hEp
  obtain ⟨s, hs, hinj⟩ := hinj
  have hR : {p | RiemannSurface.order (fun q => x q - x p) p ≠ 1}.Finite :=
    finite_setOf_order_sub_ne_one (P := (finite_poles hxm).toFinset)
      (fun p hp => mdifferentiableAt_of_comp_symm
        ((hx p).meromorphicOrderAt_nonneg_iff_analyticAt.1
          (not_lt.1 fun h => hp ((finite_poles hxm).mem_toFinset.2 h))).differentiableAt)
      (fun p hp => (finite_poles hxm).mem_toFinset.1 hp) fun p => hne _ p
  set T : Set ℂ := x '' (s ∪ {p | RiemannSurface.order (fun q => x q - x p) p ≠ 1} ∪
    {p | RiemannSurface.order l p < 0} ∪ {p | RiemannSurface.order x p < 0}) with hT
  have hTf : T.Finite := (((hs.union hR).union (finite_poles hlm)).union (finite_poles hxm)).image x
  have hTp : ∀ p, x p ∉ T → p ∉ s ∧ RiemannSurface.order (fun q => x q - x p) p = 1 ∧
      0 ≤ RiemannSurface.order l p ∧ 0 ≤ RiemannSurface.order x p := fun p hp => by
    exact ⟨fun h => hp ⟨p, .inl (.inl (.inl h)), rfl⟩,
      not_not.1 fun h => hp ⟨p, .inl (.inl (.inr h)), rfl⟩,
      not_lt.1 fun h => hp ⟨p, .inl (.inr h), rfl⟩, not_lt.1 fun h => hp ⟨p, .inr h, rfl⟩⟩
  have hroot : ∀ w ∉ T, ∀ y, eval ![y, w] E = 0 → ∃ p, l p = y ∧ x p = w := fun w hw y hy => by
    have hfin := finite_fibre hx hne w
    have hinjw : InjOn l {p | x p = w} := fun p hp q hq h => by
      obtain rfl : x p = w := hp
      exact hinj (hTp p hw).1 (hTp q ((congrArg (· ∉ T) hq).mpr hw)).1 (Prod.ext h hq.symm)
    have h1 : hfin.toFinset.image l ⊆ (slice w E).roots.toFinset := fun v hv => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
      obtain rfl : x p = w := hfin.mem_toFinset.1 hp
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hE0 _), Polynomial.IsRoot, eval_slice]
      exact eval_eq_zero (hl p) (hx p) (hTp p hw).2.2.1 (hTp p hw).2.2.2 (hEp p)
    have h2 : (slice w E).roots.toFinset.card ≤ (hfin.toFinset.image l).card := by
      rw [Finset.card_image_of_injOn (by rwa [hfin.coe_toFinset]), ← ncard_eq_toFinset_card _ hfin,
        ncard_fibre hx hne fun p hp => (hTp p ((congrArg (· ∉ T) hp).mpr hw)).2.1]
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
        ((natDegree_slice_le w E).trans hEd))
    have h3 : y ∈ hfin.toFinset.image l := by
      rw [Finset.eq_of_subset_of_card_le h1 h2, Multiset.mem_toFinset,
        Polynomial.mem_roots (hE0 _), Polynomial.IsRoot, eval_slice]
      exact hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h3
    exact ⟨p, rfl, hfin.mem_toFinset.1 hp⟩
  have hz' : ∀ z : Fin 2 → ℂ, ![z 0, z 1] = z := fun z => funext fun i => by fin_cases i <;> rfl
  refine ⟨E, hE, hE0, {p | x p ∈ T}, {z | eval z E = 0 ∧ z 1 ∈ T},
    hTf.preimage' fun w _ => finite_fibre hx hne w, ?_, fun p hp => ?_, fun p hp q hq h => ?_,
    fun z hz => ?_⟩
  · refine (hTf.biUnion fun w _ => ((slice w E).roots.toFinset.finite_toSet.image
      fun y => ![y, w])).subset fun z hz => mem_biUnion hz.2 ⟨z 0, ?_, hz' z⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hE0 _), Polynomial.IsRoot,
      eval_slice, hz']
    exact hz.1
  · exact ⟨eval_eq_zero (hl p) (hx p) (hTp p hp).2.2.1 (hTp p hp).2.2.2 (hEp p),
      fun h => hp h.2⟩
  · exact hinj (hTp p hp).1 (hTp q hq).1 (Prod.ext (congrFun h 0) (congrFun h 1))
  · obtain ⟨p, hp, hp'⟩ := hroot (z 1) (fun h => hz.2 ⟨hz.1, h⟩) (z 0) (by
      rw [hz']
      exact hz.1)
    exact ⟨p, fun h => hz.2 ⟨hz.1, hp' ▸ h⟩, by
      show ![l p, x p] = z
      rw [hp, hp', hz']⟩

end PlaneModel
