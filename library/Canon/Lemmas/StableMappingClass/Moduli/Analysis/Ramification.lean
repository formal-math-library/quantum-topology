/-
The local degrees of a meromorphic function as the orders of its differential.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.CanonicalDegree
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Maps.DisjointUnion
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Ramification of a meromorphic function

Let a function be holomorphic off finitely many poles.  At every point the order of its
differential is one less than the order of its increment, so the formula for the degree of a
differential gives the number of its critical points: on a component of genus `g` a generic cover
with `N` poles has `2 g - 2 + 2 N` of them.

## Main results

* `StableMappingClass.Moduli.formOrder_deriv_add_one`.
* `StableMappingClass.Moduli.finsum_mem_order_sub_one`: the formula on a component.
* `StableMappingClass.Moduli.IsGenericCover.ncard_critical`.
-/

open Filter Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {f : X → ℂ}
  {P : Finset X}

/-- A function holomorphic off finitely many poles is meromorphic. -/
theorem meromorphicOn_of_finset (hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hneg : ∀ p ∈ P, RiemannSurface.order f p < 0) :
    RiemannSurface.MeromorphicOn f univ := fun x _ => by
  by_cases hx : x ∈ P
  · exact meromorphicAt_of_meromorphicOrderAt_ne_zero (hneg x hx).ne
  · exact (analyticAt_chart (mem_chart_source ℂ x) <| eventually_of_mem
      (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hhol y hy).meromorphicAt

/-- At a pole the increment has the order of the function. -/
theorem order_sub_apply_of_neg {p : X} (h : RiemannSurface.order f p < 0) :
    RiemannSurface.order (fun y => f y - f p) p = RiemannSurface.order f p := by
  show meromorphicOrderAt ((f ∘ (chartAt ℂ p).symm) + fun _ => -f p) _ = _
  refine meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const _ _) (lt_of_lt_of_le h ?_)
  exact analyticAt_const.meromorphicOrderAt_nonneg

/-- **The order of the differential** is one less than the order of the increment. -/
theorem formOrder_deriv_add_one (hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hneg : ∀ p ∈ P, RiemannSurface.order f p < 0) (x : X) :
    formOrder (fun e : atlas ℂ X => deriv (f ∘ e.1.symm)) x + 1 =
      RiemannSurface.order (fun y => f y - f x) x := by
  by_cases hx : x ∈ P
  · rw [order_sub_apply_of_neg (hneg x hx)]
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (hneg x hx).ne_top
    have hm0 : m < 0 := by
      have := hneg x hx
      rw [← hm] at this
      exact_mod_cast this
    rw [formOrder, ← hm, meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.2 hm0.ne) hm.symm,
      ← WithTop.coe_one, ← WithTop.coe_add, sub_add_cancel]
  · have ha := analyticAt_chart (f := f) (mem_chart_source ℂ x) <| eventually_of_mem
      (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hhol y hy
    rw [order_sub_eq_analyticOrderAt (mem_chart_source ℂ x) ha, formOrder,
      ha.deriv.meromorphicOrderAt_eq, ← ha.analyticOrderAt_deriv_add_one]
    generalize analyticOrderAt (deriv (f ∘ (chartAt ℂ x).symm)) (chartAt ℂ x x) = k
    cases k with
    | top => simp
    | coe k => norm_cast

/-- The order on an open part is the order on the surface. -/
theorem order_comp_val (U : TopologicalSpace.Opens X) (f : X → ℂ) (y : U) :
    RiemannSurface.order (f ∘ Subtype.val) y = RiemannSurface.order f (y : X) := by
  refine meromorphicOrderAt_congr (nhdsWithin_le_nhds ?_)
  filter_upwards [(chartAt ℂ y).open_target.mem_nhds (mem_chart_target ℂ y)] with w hw
  exact congrArg f ((chartAt ℂ (y : X)).subtypeRestr_symm_apply ⟨y⟩ hw)

/-- The increment at a nearby pole or point is nowhere identically zero iff the differential is
not. -/
theorem formOrder_deriv_ne_top (hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hneg : ∀ p ∈ P, RiemannSurface.order f p < 0) {x : X}
    (h : RiemannSurface.order (fun y => f y - f x) x ≠ ⊤) :
    formOrder (fun e : atlas ℂ X => deriv (f ∘ e.1.symm)) x ≠ ⊤ := fun h' => h <| by
  rw [← formOrder_deriv_add_one hhol hneg x, h', top_add]

variable [CompactSpace X]

/-- The points where the order of the increment is not one are finitely many. -/
theorem finite_setOf_order_sub_ne_one (hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hneg : ∀ p ∈ P, RiemannSurface.order f p < 0)
    (hne : ∀ x, RiemannSurface.order (fun y => f y - f x) x ≠ ⊤) :
    {x | RiemannSurface.order (fun y => f y - f x) x ≠ 1}.Finite := by
  refine ((isMeromorphicFamily_deriv (meromorphicOn_of_finset hhol hneg)).finite_formOrder_ne_zero
    fun x => formOrder_deriv_ne_top hhol hneg (hne x)).subset fun x hx h0 => hx ?_
  rw [← formOrder_deriv_add_one hhol hneg x, h0, zero_add]

/-- **The degree formula on a component**: the orders of the increments, less one, add up to
twice the genus less two. -/
theorem finsum_mem_order_sub_one
    (hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hneg : ∀ p ∈ P, RiemannSurface.order f p < 0) (x₀ : X)
    (hne : ∀ x ∈ connectedComponent x₀, RiemannSurface.order (fun y => f y - f x) x ≠ ⊤) :
    ∑ᶠ x ∈ connectedComponent x₀,
        ((RiemannSurface.order (fun y => f y - f x) x).untop₀ - 1) =
      2 * (Surface.genus (connectedComponent x₀) : ℤ) - 2 := by
  classical
  have := ChartedSpace.locallyConnectedSpace ℂ X
  let U : TopologicalSpace.Opens X := ⟨connectedComponent x₀, isOpen_connectedComponent⟩
  have hUc : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have hUk : ConnectedSpace U :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  set h : U → ℂ := f ∘ Subtype.val with hh
  set Q : Finset U := P.subtype (· ∈ U) with hQ
  have hQmem : ∀ y : U, y ∈ Q ↔ (y : X) ∈ P := fun y => by simp [hQ]
  have hhol' : ∀ y ∉ Q, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h y := fun y hy =>
    (hhol y ((hQmem y).not.1 hy)).comp y
      ((contMDiff_subtype_val (n := (1 : WithTop ℕ∞))).mdifferentiableAt (by simp))
  have hneg' : ∀ p ∈ Q, RiemannSurface.order h p < 0 := fun p hp => by
    rw [hh, order_comp_val]
    exact hneg p ((hQmem p).1 hp)
  have hord : ∀ y : U, RiemannSurface.order (fun z => h z - h y) y =
      RiemannSurface.order (fun z => f z - f y) (y : X) := fun y =>
    order_comp_val U (fun z => f z - f y) y
  have hne' : ∀ y : U, formOrder (fun e : atlas ℂ U => deriv (h ∘ e.1.symm)) y ≠ ⊤ := fun y =>
    formOrder_deriv_ne_top hhol' hneg' (by rw [hord]; exact hne y y.2)
  have hsum := finsum_formOrder_eq_genus U hUk hUc _
    (isMeromorphicFamily_deriv (meromorphicOn_of_finset hhol' hneg')) hne'
  rw [← finsum_subtype_eq_finsum_cond]
  refine (finsum_congr fun y : U => ?_).trans hsum
  rw [← hord y, ← formOrder_deriv_add_one hhol' hneg' y]
  generalize hk : formOrder (fun e : atlas ℂ U => deriv (h ∘ e.1.symm)) y = k
  cases k with
  | top => exact absurd hk (hne' y)
  | coe k => simp [← WithTop.coe_one, ← WithTop.coe_add]

variable {n : ℕ} {C : NodalCurve n} {φ : C.carrier → ℂ} {S : Finset C.carrier}

/-- The increments of a generic cover have order one or two off the poles, and two only finitely
often. -/
theorem IsGenericCover.order_eq_one_or_two (hφ : IsGenericCover C φ S) :
    (∀ x ∉ S, RiemannSurface.order (fun y => φ y - φ x) x = ((1 : ℤ) : WithTop ℤ) ∨
      RiemannSurface.order (fun y => φ y - φ x) x = ((2 : ℤ) : WithTop ℤ)) ∧
    {x | x ∉ S ∧ RiemannSurface.order (fun y => φ y - φ x) x = ((2 : ℤ) : WithTop ℤ)}.Finite := by
  have hneg : ∀ p ∈ S, RiemannSurface.order φ p < 0 := fun p hp => by
    rw [hφ.order_pole p hp]
    exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  -- the order of an increment is one or two off the poles
  have hval : ∀ x ∉ S, RiemannSurface.order (fun y => φ y - φ x) x = ((1 : ℤ) : WithTop ℤ) ∨
      RiemannSurface.order (fun y => φ y - φ x) x = ((2 : ℤ) : WithTop ℤ) := fun x hx => by
    have h2 := hφ.order_le x hx
    have ha := analyticAt_chart (f := φ) (mem_chart_source ℂ x) <| eventually_of_mem
      (S.finite_toSet.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hφ.mdifferentiableAt y hy
    rw [order_sub_eq_analyticOrderAt (mem_chart_source ℂ x) ha] at h2 ⊢
    have h1 : analyticOrderAt (fun w => (φ ∘ (chartAt ℂ x).symm) w -
        (φ ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) (chartAt ℂ x x) ≠ 0 :=
      analyticOrderAt_ne_zero.2 ⟨ha.sub analyticAt_const, sub_self _⟩
    generalize analyticOrderAt (fun w => (φ ∘ (chartAt ℂ x).symm) w -
      (φ ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) (chartAt ℂ x x) = k at h1 h2 ⊢
    cases k with
    | top => simp at h2
    | coe k =>
      simp only [ENat.map_natCast] at h2 ⊢
      have hk : (k : ℤ) ≤ 2 := by exact_mod_cast h2
      have hk0 : k ≠ 0 := fun h => h1 (by simp [h])
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
  have hne : ∀ x, RiemannSurface.order (fun y => φ y - φ x) x ≠ ⊤ := fun x => by
    by_cases hx : x ∈ S
    · simp [order_sub_apply_of_neg (hneg x hx), hφ.order_pole x hx]
    · rcases hval x hx with h | h <;> simp [h]
  refine ⟨hval, (finite_setOf_order_sub_ne_one hφ.mdifferentiableAt hneg hne).subset
    fun x hx h => ?_⟩
  have := hx.2.symm.trans h
  rw [← WithTop.coe_one] at this
  simp at this

/-- The critical points of a generic cover on a component. -/
theorem IsGenericCover.ncard_critical (hφ : IsGenericCover C φ S) (x₀ : C.carrier) :
    (({x | x ∉ S ∧ RiemannSurface.order (fun y => φ y - φ x) x = ((2 : ℤ) : WithTop ℤ)} ∩
        connectedComponent x₀).ncard : ℤ) =
      2 * (Surface.genus (connectedComponent x₀) : ℤ) - 2 +
        2 * (((S : Set C.carrier) ∩ connectedComponent x₀).ncard : ℤ) := by
  classical
  have hneg : ∀ p ∈ S, RiemannSurface.order φ p < 0 := fun p hp => by
    rw [hφ.order_pole p hp]
    exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  obtain ⟨hval, hfin⟩ := hφ.order_eq_one_or_two
  have hpole : ∀ p ∈ S, RiemannSurface.order (fun y => φ y - φ p) p =
      ((-1 : ℤ) : WithTop ℤ) := fun p hp => by
    rw [order_sub_apply_of_neg (hneg p hp), hφ.order_pole p hp]
  have hne : ∀ x, RiemannSurface.order (fun y => φ y - φ x) x ≠ ⊤ := fun x => by
    by_cases hx : x ∈ S
    · simp [hpole x hx]
    · rcases hval x hx with h | h <;> simp [h]
  have hsum := finsum_mem_order_sub_one hφ.mdifferentiableAt hneg x₀ fun x _ => hne x
  set crit := {x | x ∉ S ∧ RiemannSurface.order (fun y => φ y - φ x) x = ((2 : ℤ) : WithTop ℤ)}
    with hcrit
  set K := connectedComponent x₀
  set T := (hfin.toFinset ∪ S).filter (· ∈ K) with hT
  rw [finsum_mem_eq_sum_of_inter_support_eq (t := T) _ ?_,
    Finset.sum_congr rfl (g := fun x => (if x ∈ crit then (1 : ℤ) else 0) -
      if x ∈ S then 2 else 0) fun x hx => ?_, Finset.sum_sub_distrib] at hsum
  · have hc : ∑ x ∈ T, (if x ∈ crit then (1 : ℤ) else 0) = ((crit ∩ K).ncard : ℤ) := by
      rw [Finset.sum_boole, ← ncard_coe_finset]
      congr 2
      ext x
      simp only [hT, Finset.coe_filter, Finset.mem_filter, Finset.mem_union, hfin.mem_toFinset,
        mem_inter_iff, mem_ofPred_eq]
      tauto
    have hs : ∑ x ∈ T, (if x ∈ S then (2 : ℤ) else 0) =
        2 * (((S : Set C.carrier) ∩ K).ncard : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, ← ncard_coe_finset]
      congr 3
      ext x
      simp only [hT, Finset.coe_filter, Finset.mem_filter, Finset.mem_union, hfin.mem_toFinset,
        mem_inter_iff, mem_ofPred_eq, Finset.mem_coe]
      tauto
    rw [hc, hs] at hsum
    linarith
  · by_cases hxS : x ∈ S
    · simp [hpole x hxS, hxS, show x ∉ crit from fun h => h.1 hxS]
    · rcases hval x hxS with h | h
      · simp [h, hxS, show x ∉ crit from fun h' => by have := h'.2.symm.trans h; simp at this]
      · simp [h, hxS, show x ∈ crit from ⟨hxS, h⟩]
  · ext x
    simp only [mem_inter_iff, Function.mem_support, hT, Finset.coe_filter, Finset.mem_union,
      hfin.mem_toFinset, mem_ofPred_eq]
    constructor
    · rintro ⟨hxK, h0⟩
      refine ⟨⟨?_, hxK⟩, h0⟩
      by_contra hcS
      rw [not_or] at hcS
      rcases hval x hcS.2 with h | h
      · exact h0 (by simp [h])
      · exact hcS.1 ⟨hcS.2, h⟩
    · exact fun h => ⟨h.1.2, h.2⟩

end StableMappingClass.Moduli
