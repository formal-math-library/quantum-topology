/-
No infinitesimal deformation of a cover fixes its critical values, node values and marks.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.DivisorDegree
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Construct

/-!
# Functions vanishing at the critical and special points of a cover

Let `f` be a generic cover of the sphere by a stable curve.  A function with at most double poles
at the poles of `f`, holomorphic elsewhere and zero at the critical points, branches and marked
points vanishes identically: on a component it would have more zeros than poles.

## Main results

* `StableMappingClass.Moduli.isClopen_setOf_order_eq_top`.
* `StableMappingClass.Moduli.eq_zero_of_eq_zero_at_critical`.
-/

open Filter Set
open scoped Manifold ContDiff Topology

namespace StableMappingClass.Moduli

section Order

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- The points near which a meromorphic function is zero form an open and closed set. -/
theorem isClopen_setOf_order_eq_top {u : X → ℂ} (hu : RiemannSurface.MeromorphicOn u univ) :
    IsClopen {x | RiemannSurface.order u x = ⊤} := by
  refine ⟨⟨?_⟩, ?_⟩ <;> refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  · filter_upwards [eventually_order_eq_zero hu hx] with y hy
    show RiemannSurface.order u y ≠ ⊤
    rcases eq_or_ne y x with rfl | hyx
    · exact hx
    · simp [hy hyx]
  · set φ := chartAt ℂ x
    have h0 : ∀ᶠ z in 𝓝[≠] φ x, u (φ.symm z) = 0 := meromorphicOrderAt_eq_top_iff.1 hx
    obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h0)
    filter_upwards [(φ.continuousAt (mem_chart_source ℂ x)).preimage_mem_nhds
      (hVo.mem_nhds hxV), φ.open_source.mem_nhds (mem_chart_source ℂ x)] with y hyV hys
    rcases eq_or_ne y x with rfl | hyx
    · exact hx
    show RiemannSurface.order u y = ⊤
    rw [order_eq_meromorphicOrderAt u hys, meromorphicOrderAt_eq_top_iff]
    have hne : φ y ≠ φ x := fun h => hyx (φ.injOn hys (mem_chart_source ℂ x) h)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hyV),
      mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hne)] with z hzV hzne
    exact hV z hzV hzne

end Order

variable {g n : ℕ} {C : StableNodalCurve g n} {f u : C.carrier → ℂ} {P : Finset C.carrier}

/-- **A deformation of a cover which fixes all its parameters is zero.**  If on every component
the cover has `2g - 2` critical points more than twice its poles, a function with at most double
poles at the poles of the cover, holomorphic elsewhere and zero at the critical points, branches
and marked points is zero. -/
theorem eq_zero_of_eq_zero_at_critical (hf : IsGenericCover (toNodalCurve C) f P)
    (hcount : ∀ x₀, (({x | x ∉ P ∧ RiemannSurface.order (fun y => f y - f x) x =
      ((2 : ℤ) : WithTop ℤ)} ∩ connectedComponent x₀).ncard : ℤ) =
        2 * (Surface.genus (connectedComponent x₀) : ℤ) - 2 +
          2 * (((P : Set C.carrier) ∩ connectedComponent x₀).ncard : ℤ))
    (hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u x)
    (hmer : ∀ p ∈ P, RiemannSurface.MeromorphicAt u p)
    (hpole : ∀ p ∈ P, ((-2 : ℤ) : WithTop ℤ) ≤ RiemannSurface.order u p)
    (hcrit : ∀ x ∉ P, RiemannSurface.order (fun y => f y - f x) x = ((2 : ℤ) : WithTop ℤ) →
      u x = 0)
    (hspecial : ∀ x ∈ range C.mark ∪ C.branchSet, u x = 0) :
    ∀ x ∉ P, u x = 0 := by
  classical
  intro x₀ hx₀
  by_contra hne
  have := C.compactSpace
  set K := connectedComponent x₀ with hK
  have hana : ∀ x ∉ P, AnalyticAt ℂ (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := fun x hx =>
    analyticAt_chart (mem_chart_source ℂ x) <| eventually_of_mem
      (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hhol y hy
  have hmeru : RiemannSurface.MeromorphicOn u univ := fun x _ => by
    by_cases hx : x ∈ P
    · exact hmer x hx
    · exact (hana x hx).meromorphicAt
  have hord : ∀ x ∉ P, RiemannSurface.order u x =
      (analyticOrderAt (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)).map Nat.cast := fun x hx =>
    (hana x hx).meromorphicOrderAt_eq
  -- the function is zero near no point of the component
  have hfin : ∀ x ∈ K, RiemannSurface.order u x ≠ ⊤ := by
    intro x hx htop
    have hsub := isPreconnected_connectedComponent.subset_isClopen
      (isClopen_setOf_order_eq_top hmeru) ⟨x, hx, htop⟩ (mem_connectedComponent (x := x₀))
    have h0 : analyticOrderAt (u ∘ (chartAt ℂ x₀).symm) (chartAt ℂ x₀ x₀) = 0 :=
      (hana x₀ hx₀).analyticOrderAt_eq_zero.2 (by simpa using hne)
    rw [mem_ofPred_eq, hord x₀ hx₀, h0] at hsub
    simp at hsub
  have hnonneg : ∀ x ∉ P, 0 ≤ (RiemannSurface.order u x).untop₀ := fun x hx => by
    rw [hord x hx]
    cases analyticOrderAt (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) with
    | top => simp
    | coe k => simp
  have hzero : ∀ x ∈ K, x ∉ P → u x = 0 → 1 ≤ (RiemannSurface.order u x).untop₀ := by
    intro x hxK hx h0
    have h1 := hfin x hxK
    have h2 : analyticOrderAt (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 :=
      analyticOrderAt_ne_zero.2 ⟨hana x hx, by simpa using h0⟩
    rw [hord x hx] at h1 ⊢
    generalize analyticOrderAt (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = k at h1 h2
    cases k with
    | top => simp at h1
    | coe k =>
      have : k ≠ 0 := fun h => h2 (by simp [h])
      simp only [ENat.map_natCast, WithTop.untop₀_coe]
      omega
  have := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  have hclopen : IsClopen K :=
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hsum := finsum_mem_order_eq_zero hclopen hmeru hfin
  -- the special points and the critical points are zeros
  set crit := {x | x ∉ P ∧ RiemannSurface.order (fun y => f y - f x) x = ((2 : ℤ) : WithTop ℤ)}
    with hcritdef
  set special := range C.mark ∪ C.branchSet with hspecdef
  have hspec : ∀ x ∈ special, x ∉ P ∧ x ∉ crit := fun x hx => by
    have h := hf.special x (by
      rw [NodalCurve.specialSet, toNodalCurve_branchSet, union_comm]
      exact hx)
    exact ⟨h.1, fun hc => by
      have := hc.2.symm.trans h.2
      simp at this⟩
  have hsupp : {x | x ∈ K ∧ RiemannSurface.order u x ≠ 0}.Finite := by
    obtain ⟨t, htK, ht⟩ := hclopen.1.isCompact.elim_nhds_subcover
      (fun x => {y | x ∈ K → y ≠ x → RiemannSurface.order u y = 0}) fun x hx =>
        (eventually_order_eq_zero hmeru (hfin x hx)).mono fun y hy _ => hy
    refine t.finite_toSet.subset fun y hy => ?_
    obtain ⟨x, hxt, hx⟩ := mem_iUnion₂.1 (ht hy.1)
    by_contra hyt
    exact hy.2 (hx (htK x hxt) fun h => hyt (h ▸ hxt))
  set T := hsupp.toFinset ∪ P.filter (· ∈ K) with hT
  set Z := (crit ∪ special) ∩ K with hZ
  have hZT : Z ⊆ T := by
    rintro x ⟨hx, hxK⟩
    have h1 : x ∉ P ∧ u x = 0 := hx.elim (fun h => ⟨h.1, hcrit x h.1 h.2⟩)
      fun h => ⟨(hspec x h).1, hspecial x h⟩
    have h2 := hzero x hxK h1.1 h1.2
    refine Finset.mem_union_left _ (hsupp.mem_toFinset.2 ⟨hxK, fun h0 => ?_⟩)
    simp [h0] at h2
  have hbound : ∀ x ∈ T, (if x ∈ Z then (1 : ℤ) else 0) - (if x ∈ P then 2 else 0) ≤
      (RiemannSurface.order u x).untop₀ := by
    intro x hx
    by_cases hP : x ∈ P
    · have hZP : x ∉ Z := fun h => h.1.elim (fun hc => hc.1 hP) fun hs => (hspec x hs).1 hP
      simp only [if_neg hZP, if_pos hP]
      have := hpole x hP
      cases ho : RiemannSurface.order u x with
      | top => simp
      | coe m =>
        rw [ho] at this
        have : (-2 : ℤ) ≤ m := by exact_mod_cast this
        simp only [WithTop.untop₀_coe]
        omega
    · by_cases hxZ : x ∈ Z
      · simp only [if_pos hxZ, if_neg hP, sub_zero]
        refine hzero x hxZ.2 hP ?_
        exact hxZ.1.elim (fun hc => hcrit x hP hc.2) fun hs => hspecial x hs
      · simpa [if_neg hxZ, if_neg hP] using hnonneg x hP
  have hsumT : ∑ x ∈ T, (RiemannSurface.order u x).untop₀ = 0 := by
    rw [← hsum]
    refine (finsum_mem_eq_sum_of_inter_support_eq _ ?_).symm
    ext x
    simp only [mem_inter_iff, Function.mem_support, hT, Finset.coe_union, Finset.coe_filter,
      Set.Finite.coe_toFinset, mem_union, mem_ofPred_eq]
    constructor
    · exact fun h => ⟨Or.inl ⟨h.1, fun h0 => h.2 (by simp [h0])⟩, h.2⟩
    · rintro ⟨h | h, h0⟩
      exacts [⟨h.1, h0⟩, ⟨h.2, h0⟩]
  have hle := Finset.sum_le_sum hbound
  rw [hsumT, Finset.sum_sub_distrib] at hle
  have hZc : ∑ x ∈ T, (if x ∈ Z then (1 : ℤ) else 0) = Z.ncard := by
    rw [Finset.sum_boole, ← ncard_coe_finset, Finset.coe_filter]
    congr 2
    exact Set.ext fun x => ⟨fun h => h.2, fun h => ⟨hZT h, h⟩⟩
  have hPc : ∑ x ∈ T, (if x ∈ P then (2 : ℤ) else 0) =
      2 * (((P : Set C.carrier) ∩ K).ncard : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, ← ncard_coe_finset]
    congr 3
    ext x
    simp only [Finset.coe_filter, mem_ofPred_eq, hT, Finset.mem_union, Finset.mem_filter,
      Set.Finite.mem_toFinset, mem_inter_iff, Finset.mem_coe]
    constructor
    · rintro ⟨h | h, hP⟩
      exacts [⟨hP, h.1⟩, ⟨hP, h.2⟩]
    · exact fun h => ⟨Or.inr ⟨h.1, h.2⟩, h.1⟩
  have hZfin : Z.Finite := T.finite_toSet.subset hZT
  have hcard : Z.ncard = (crit ∩ K).ncard + (special ∩ K).ncard := by
    rw [hZ, union_inter_distrib_right]
    refine ncard_union_eq ?_ (hZfin.subset (inter_subset_inter_left _ subset_union_left))
      (hZfin.subset (inter_subset_inter_left _ subset_union_right))
    exact disjoint_left.2 fun x hc hs => (hspec x hs.1).2 hc.1
  rw [hZc, hPc, hcard] at hle
  have hstab := three_le_genus_add_ncard C x₀
  have hc := hcount x₀
  push_cast at hle
  have hc' : ((crit ∩ K).ncard : ℤ) = 2 * (Surface.genus K : ℤ) - 2 +
      2 * (((P : Set C.carrier) ∩ K).ncard : ℤ) := hc
  have hstab' : 3 ≤ 2 * Surface.genus K + (special ∩ K).ncard := hstab
  omega

end StableMappingClass.Moduli
