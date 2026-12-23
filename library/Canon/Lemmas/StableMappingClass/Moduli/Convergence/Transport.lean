/-
Curves nearly within nodal data along isomorphisms.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Basic.NodalCurve
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.OfLe
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Deformation

/-!
# Nearly within along isomorphisms

An isomorphism carries marked discs and necks to marked discs and necks, so a curve isomorphic to
one nearly within nodal data is so by the composite map.  A stable curve is nearly within itself
by the identity, the pieces left out being the coordinate discs.

## Main results

* `StableMappingClass.Moduli.IsNearlyWithinBy.comp_iso`
* `StableMappingClass.Moduli.isNearlyWithinBy_id`
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X ι : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {g n : ℕ}
  {C D E : StableNodalCurve g n} {e : RiemannSurface.Biholomorph D.carrier E.carrier}

/-- An isomorphism carries the special points onto the special points. -/
theorem IsNodalIso.image_special (he : IsNodalIso D E e) :
    e.toEquiv '' (D.branchSet ∪ range D.mark) = E.branchSet ∪ range E.mark := by
  rw [image_union, ← range_comp,
    show e.toEquiv ∘ D.mark = E.mark from funext fun i => (he.2 i).symm]
  congr 1
  ext y
  obtain ⟨x, rfl⟩ := e.toEquiv.surjective y
  rw [e.toEquiv.injective.mem_set_image, he.mem_branchSet_iff]

/-- An isomorphism carries a marked disc to a marked disc. -/
theorem IsMarkedDisc.map {A N : Set D.carrier} {p : D.carrier} (hN : IsMarkedDisc D A p N)
    (he : IsNodalIso D E e) :
    IsMarkedDisc E (e.toEquiv '' A) (e.toEquiv p) (e.toEquiv '' N) := by
  obtain ⟨a, ha, rfl, rfl, rfl, hp⟩ := hN
  refine ⟨(ContinuousMap.mk e.toEquiv e.mdifferentiable_toFun.continuous).comp a,
    e.toEquiv.injective.comp ha, range_comp e.toEquiv a, image_comp e.toEquiv a _, rfl, ?_⟩
  rw [← he.image_special, ← image_inter e.toEquiv.injective, hp, image_singleton]

/-- An isomorphism carries a neck to a neck. -/
theorem IsNeck.map {A B N : Set D.carrier} (hN : IsNeck D A B N) (he : IsNodalIso D E e) :
    IsNeck E (e.toEquiv '' A) (e.toEquiv '' B) (e.toEquiv '' N) := by
  obtain ⟨a, ha, rfl, rfl, rfl, hd⟩ | ⟨p, q, P, Q, hpq, hPQ, rfl, hP, hQ⟩ := hN
  · refine .inl ⟨(ContinuousMap.mk e.toEquiv e.mdifferentiable_toFun.continuous).comp a,
      e.toEquiv.injective.comp ha, range_comp e.toEquiv a, image_comp e.toEquiv a _,
      image_comp e.toEquiv a _, ?_⟩
    rw [← he.image_special]
    exact (disjoint_image_iff e.toEquiv.injective).2 hd
  · refine .inr ⟨_, _, _, _, ?_, (disjoint_image_iff e.toEquiv.injective).2 hPQ,
      (image_union _ _ _).symm, hP.map he, hQ.map he⟩
    rw [← he.1]
    exact ⟨s(p, q), hpq, Sym2.map_mk _ _ _⟩

/-- **A curve isomorphic to one nearly within is nearly within by the composite.** -/
theorem IsNearlyWithinBy.comp_iso {z : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ} {r ε : ℝ}
    {h : X → D.carrier} (hD : IsNearlyWithinBy z r ε D h) (he : IsNodalIso D E e) :
    IsNearlyWithinBy z r ε E (e.toEquiv ∘ h) := by
  obtain ⟨U, neck, cap, hU, hKU, hh, hinj, hdil, hfree, hneck, hcap, hdis, hcov⟩ := hD
  have hd : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e.toEquiv :=
    contMDiff_real_of_mdifferentiable e.mdifferentiable_toFun
  have hd' := hasDilatationLE_of_isOpenEmbedding e.mdifferentiable_toFun
    (biholHomeomorph e).isOpenEmbedding (h '' core z r) le_rfl
  refine ⟨U, fun k => e.toEquiv '' neck k, fun i => e.toEquiv '' cap i, hU, hKU,
    hd.comp_contMDiffOn hh, e.toEquiv.injective.comp_injOn hinj, ?_, ?_, fun k => ?_, fun i => ?_,
    ?_, ?_⟩
  · simpa using HasDilatationLE.comp hd' hdil
      (fun x hx => (hh.contMDiffAt (hU.mem_nhds (hKU hx))).mdifferentiableAt one_ne_zero)
      (fun x _ => hd.contMDiffAt.mdifferentiableAt one_ne_zero) (by simp)
  · rw [image_comp, ← he.image_special]
    exact (disjoint_image_iff e.toEquiv.injective).2 hfree
  · simp only [image_comp]
    exact ⟨(hneck k).1.map he, by
      rw [← image_inter e.toEquiv.injective, (hneck k).2, image_union]⟩
  · simp only [image_comp, he.2 i]
    exact ⟨(hcap i).1.map he, by rw [← image_inter e.toEquiv.injective, (hcap i).2]⟩
  · have : (Sum.elim (fun k => e.toEquiv '' neck k) fun i => e.toEquiv '' cap i) =
        fun s => e.toEquiv '' Sum.elim neck cap s := funext fun s => by cases s <;> rfl
    rw [this]
    exact fun s t hst => (disjoint_image_iff e.toEquiv.injective).2 (hdis hst)
  · rw [image_comp, ← image_iUnion, ← image_iUnion, ← image_union, ← image_union, hcov,
      image_univ, e.toEquiv.surjective.range_eq]

/-- A coordinate disc of a stable curve is a marked disc. -/
theorem isMarkedDisc_coordinate
    {z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ}
    (hz : IsCoordinateSystem (Sum.elim (toNodalCurve C).branch C.mark) z) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (s : (Fin C.nodes × Bool) ⊕ Fin n) :
    IsMarkedDisc C (rim (z s) r) (Sum.elim (toNodalCurve C).branch C.mark s)
      ((z s).symm '' closedBall 0 r) := by
  set p := Sum.elim (toNodalCurve C).branch C.mark
  have hmem : ∀ w : closedBall (0 : ℂ) 1, (r : ℂ) * w ∈ closedBall (0 : ℂ) r := fun w => by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 w.2)
  have htar : closedBall (0 : ℂ) r ⊆ (z s).target :=
    (closedBall_subset_closedBall hr1).trans (hz.1 s).2.2.2
  have hzero : (z s).symm 0 = p s := by rw [← (hz.1 s).2.2.1, (z s).left_inv (hz.1 s).2.1]
  have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  refine ⟨⟨fun w => (z s).symm (r * w), (z s).continuousOn_symm.comp_continuous (by fun_prop)
    fun w => htar (hmem w)⟩, fun v w h => Subtype.ext (mul_left_cancel₀ hne
      ((z s).symm.injOn (htar (hmem v)) (htar (hmem w)) h)), ?_, ?_, ?_, ?_⟩
  · refine Subset.antisymm (range_subset_iff.2 fun w => mem_image_of_mem _ (hmem w)) ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨⟨v / r, ?_⟩, congrArg (z s).symm (mul_div_cancel₀ v hne)⟩
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
      div_le_one hr]
    exact mem_closedBall_zero_iff.1 hv
  · ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨r * w, mem_sphere_zero_iff_norm.2 ?_, rfl⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, show ‖(w : ℂ)‖ = 1 from hw,
        mul_one]
    · rintro ⟨v, hv, rfl⟩
      have hv' : ‖v / r‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.1 hv,
          div_self hr.ne']
      exact ⟨⟨v / r, mem_closedBall_zero_iff.2 hv'.le⟩, hv',
        congrArg (z s).symm (mul_div_cancel₀ v hne)⟩
  · show (z s).symm (r * 0) = p s
    rw [mul_zero, hzero]
  · have hrange : C.branchSet ∪ range C.mark = range p := by
      rw [Sum.elim_range, ← toNodalCurve_branchSet]
      rfl
    ext y
    simp only [hrange, mem_inter_iff, mem_singleton_iff]
    refine ⟨?_, fun hy => hy ▸ ⟨⟨0, mem_closedBall_self hr.le, hzero⟩, mem_range_self s⟩⟩
    rintro ⟨⟨v, hv, rfl⟩, t, ht⟩
    rcases eq_or_ne t s with rfl | hts
    · exact ht.symm
    · refine absurd (mem_image_of_mem _ (closedBall_subset_closedBall hr1 hv))
        (disjoint_left.1 (hz.2 hts) ⟨0, mem_closedBall_self zero_le_one, ?_⟩)
      rw [← (hz.1 t).2.2.1, (z t).left_inv (hz.1 t).2.1, ← ht]

/-- **A stable curve is nearly within itself by the identity.** -/
theorem isNearlyWithinBy_id
    {z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ}
    (hz : IsCoordinateSystem (Sum.elim (toNodalCurve C).branch C.mark) z) {r ε : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (hε : 0 ≤ ε) : IsNearlyWithinBy z r ε C id := by
  set p := Sum.elim (toNodalCurve C).branch C.mark
  set N := fun s => (z s).symm '' closedBall 0 r
  have hdisj : ∀ s t, s ≠ t → Disjoint (N s) (N t) := fun s t hst =>
    (hz.2 hst).mono (image_mono (closedBall_subset_closedBall hr1))
      (image_mono (closedBall_subset_closedBall hr1))
  have hmeet : ∀ s, N s ∩ core z r = rim (z s) r := fun s => by
    refine Subset.antisymm ?_ fun y hy =>
      ⟨image_mono sphere_subset_closedBall hy, hz.rim_subset_core hr1 s hy⟩
    rintro _ ⟨⟨v, hv, rfl⟩, hc⟩
    refine ⟨v, ?_, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with h | h
    · exact absurd (mem_image_of_mem _ (mem_ball_zero_iff.2 h)) (hc s)
    · exact mem_sphere_zero_iff_norm.2 h
  refine ⟨univ, fun k => N (.inl (k, false)) ∪ N (.inl (k, true)), fun i => N (.inr i),
    isOpen_univ, subset_univ _, contMDiff_id.contMDiffOn, injective_id.injOn,
    hasDilatationLE_of_isOpenEmbedding mdifferentiable_id IsOpenEmbedding.id _ hε, ?_,
    fun k => ?_, fun i => ?_, ?_, ?_⟩
  · rw [image_id, disjoint_left]
    rintro y hy hy'
    obtain ⟨t, rfl⟩ : y ∈ range p := by
      rwa [Sum.elim_range, ← show (toNodalCurve C).branchSet = range (toNodalCurve C).branch from
        rfl, toNodalCurve_branchSet]
    exact hy t ⟨0, mem_ball_self hr, by rw [← (hz.1 t).2.2.1, (z t).left_inv (hz.1 t).2.1]⟩
  · simp only [image_id]
    refine ⟨.inr ⟨_, _, _, _, ?_, hdisj _ _ (by simp), rfl, isMarkedDisc_coordinate hz hr hr1 _,
      isMarkedDisc_coordinate hz hr hr1 _⟩, by rw [union_inter_distrib_right, hmeet, hmeet]⟩
    exact ⟨k, rfl⟩
  · simp only [image_id]
    exact ⟨isMarkedDisc_coordinate hz hr hr1 _, hmeet _⟩
  · rintro (k | i) (k' | i') hne <;> simp only [Function.onFun, Sum.elim_inl, Sum.elim_inr,
      disjoint_union_left, disjoint_union_right]
    · have hk : k ≠ k' := fun h => hne (congrArg _ h)
      exact ⟨⟨hdisj _ _ (by simp [hk]), hdisj _ _ (by simp)⟩, hdisj _ _ (by simp),
        hdisj _ _ (by simp [hk])⟩
    · exact ⟨hdisj _ _ (by simp), hdisj _ _ (by simp)⟩
    · exact ⟨hdisj _ _ (by simp), hdisj _ _ (by simp)⟩
    · exact hdisj _ _ fun h => hne (by rw [Sum.inr.inj h])
  · refine eq_univ_of_forall fun y => ?_
    rw [image_id]
    by_cases hy : y ∈ core z r
    · exact Or.inl (Or.inl hy)
    obtain ⟨s, hs⟩ := not_forall_not.1 hy
    have hs' : y ∈ N s := image_mono ball_subset_closedBall hs
    rcases s with ⟨k, _ | _⟩ | i
    exacts [Or.inl (Or.inr (mem_iUnion.2 ⟨k, Or.inl hs'⟩)),
      Or.inl (Or.inr (mem_iUnion.2 ⟨k, Or.inr hs'⟩)), Or.inr (mem_iUnion.2 ⟨i, hs'⟩)]

end StableMappingClass.Moduli
