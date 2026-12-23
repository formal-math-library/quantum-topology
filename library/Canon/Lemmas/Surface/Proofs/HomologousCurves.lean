/-
Bounding pairs are pairs of homologous curves.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.SystemLagrangian
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SeparatingCircle
import Canon.Lemmas.SingularHomology.PlaneClass
import Canon.Lemmas.StableMappingClass.BoundingPair.CapHomology
import Canon.Lemmas.StableMappingClass.BoundingPair.HomologyTwist
import Canon.Lemmas.Surface.ClosedType
import Canon.Lemmas.Surface.PairSides
import Canon.Surface.BoundingPair

/-!
# Bounding pairs are pairs of homologous curves

Some sources call two disjoint curves of a surface a bounding pair when they are homologous and not
isotopic, others when they separate the surface together and not alone.  On a compact surface with
at most one boundary circle this is the same for curves that do not separate.

If the curves have the same two sides, the indicator of one side jumps by one sign along each curve,
so by the degree relation every map to the circle has, up to one sign, the same degree on both, and
on a closed surface these degrees determine the homology class.  Conversely disjoint circles with
connected complement are independent, and a separating circle is null-homologous.  A boundary circle
is filled with a disc, which does not change first homology.

## Main results

* `Surface.circleClass_eq_or_neg_iff_card`: homologous curves separate together.
* `Surface.isBoundingPair_iff_homologous`: bounding pairs.
-/

open Set Filter Metric Topology Function Complex HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis AlgebraicTopology
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Surface

/-- Two disjoint simple closed curves do not cover a connected space. -/
theorem compl_union_nonempty {X : Type*} [TopologicalSpace X] [T2Space X] [PreconnectedSpace X]
    {c d : Circle → X} (hc : Continuous c) (hd : Continuous d)
    (hcd : Disjoint (range c) (range d)) : (range c ∪ range d)ᶜ.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
  obtain ⟨x, -, h1, h2⟩ := isPreconnected_closed_iff.1 (isPreconnected_univ (α := X)) _ _
    (isCompact_range hc).isClosed (isCompact_range hd).isClosed h.ge ⟨c 1, mem_univ _, 1, rfl⟩
    ⟨d 1, mem_univ _, 1, rfl⟩
  exact disjoint_left.1 hcd h1 h2

section Smooth

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- The indicator of one side of two disjoint smooth circles jumps by one sign along the first. -/
private theorem exists_hasJump_indicator {a b : Fin 1 → Circle → X} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Disjoint (range (a 0)) (range (b 0))) {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V)
    (hUV : U ∪ V = (range (a 0) ∪ range (b 0))ᶜ) (haUV : range (a 0) ⊆ closure U ∩ closure V) :
    ∃ n : ℤˣ, ∀ θ, HasJump (U.indicator fun _ => (1 : ℤ)) (a 0) θ n := by
  classical
  set f : X → ℤ := U.indicator fun _ => 1
  have hf1 : ∀ x ∈ U, f x = 1 := fun x hx => indicator_of_mem hx _
  have hf0 : ∀ x ∈ V, f x = 0 := fun x hx => indicator_of_notMem (disjoint_right.1 hd hx) _
  have hf : ∀ p ∉ range (a 0) ∪ range (b 0), ∀ᶠ z in 𝓝 p, f z = f p := fun p hp => by
    rcases (hUV.ge hp : p ∈ U ∪ V) with h | h
    · exact (hU.eventually_mem h).mono fun z hz => by rw [hf1 z hz, hf1 p h]
    · exact (hV.eventually_mem h).mono fun z hz => by rw [hf0 z hz, hf0 p h]
  have hoff : ∀ θ, ∀ j, a 0 (Circle.exp θ) ∉ range (b j) := fun θ j h => by
    rw [Subsingleton.elim j 0] at h
    exact disjoint_left.1 hab ⟨_, rfl⟩ h
  have hloc : ∀ θ, ∃ n : ℤ, ∀ᶠ s in 𝓝 θ, HasJump f (a 0) s n := fun θ => by
    obtain ⟨n, -, hn⟩ := exists_eventually_hasJump (ha.injective 0) (ha.contMDiff 0)
      (ha.velocity_ne_zero 0) (x₀ := a 0 (Circle.exp θ)) (θ := θ) (mem_chart_source ℂ _) (f := f)
      (((hb.isClosed_range 0).isOpen_compl.eventually_mem (hoff θ 0)).mono fun y hy hya =>
        hf y fun h => h.elim hya hy)
    exact ⟨n, hn.mono fun s hs => hs.1⟩
  choose n hn using hloc
  have hnl : IsLocallyConstant n := (IsLocallyConstant.iff_eventually_eq _).2 fun θ =>
    (hn θ).mono fun s hs => (hn s).self_of_nhds.unique hs
  have hJ : ∀ θ, HasJump f (a 0) θ (n 0) := fun θ =>
    hnl.apply_eq_of_preconnectedSpace 0 θ ▸ (hn θ).self_of_nhds
  have hcurves : offCurves (range ∘ a) (range ∘ b) = (range (a 0) ∪ range (b 0))ᶜ := by
    have h : ∀ t : Fin 1 → Set X, (⋃ i, t i) = t 0 := fun t => iSup_unique (f := t)
    simp only [offCurves, curveUnion, h, comp_apply]
  have hn0 : n 0 ≠ 0 := fun h => by
    obtain ⟨v, hv, -⟩ := exists_hasValueNear_of_mem_lower ha hb
      (fun p hp => hf p (hcurves.le hp)) 0 0 (hoff 0) (h ▸ hJ 0)
    obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 hv
    obtain ⟨y, hyO, hyU⟩ := mem_closure_iff.1 (haUV (mem_range_self _)).1 O hOo hxO
    obtain ⟨z, hzO, hzV⟩ := mem_closure_iff.1 (haUV (mem_range_self _)).2 O hOo hxO
    have h1 := hO y hyO (hcurves.ge (hUV.le (Or.inl hyU)))
    have h2 := hO z hzO (hcurves.ge (hUV.le (Or.inr hzV)))
    rw [hf1 y hyU] at h1
    rw [hf0 z hzV] at h2
    omega
  have hval : ∀ x, f x = 0 ∨ f x = 1 := fun x => by
    by_cases hx : x ∈ U
    exacts [Or.inr (hf1 x hx), Or.inl (indicator_of_notMem hx _)]
  have hun : n 0 = 1 ∨ n 0 = -1 := by
    obtain ⟨ε, hε⟩ := (hJ 0).exists
    rcases hval (sidePoint (a 0) 0 ε) with h | h <;>
      rcases hval (sidePoint (a 0) 0 (-ε)) with h' | h' <;> rw [h, h'] at hε <;> omega
  rcases hun with h | h
  · exact ⟨1, fun θ => by simpa [h] using hJ θ⟩
  · exact ⟨-1, fun θ => by simpa [h] using hJ θ⟩

/-- **Two smooth circles with common sides are homologous up to sign**, as every map to the circle
sees. -/
theorem exists_degree_eq_of_sides [CompactSpace X] {c d : Circle → X}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hd : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ d) (hcd : Disjoint (range c) (range d))
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hdis : Disjoint U V)
    (hUV : U ∪ V = (range c ∪ range d)ᶜ) (hcl : range c ∪ range d ⊆ closure U ∩ closure V) :
    ∃ ε : ℤˣ, ∀ u : C(X, Circle), Circle.degree (u.comp ⟨c, hc.isEmbedding.continuous⟩) =
      ε * Circle.degree (u.comp ⟨d, hd.isEmbedding.continuous⟩) := by
  classical
  have hfam : ∀ {e : Circle → X}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ e →
      IsCurveFamily fun _ : Fin 1 => e := fun he =>
    FloerAnalysis.Diag.isCurveFamily_of_isSmoothEmbedding (fun _ => he) fun i j h =>
      absurd (Subsingleton.elim i j) h
  obtain ⟨m, hm⟩ := exists_hasJump_indicator (hfam hc) (hfam hd) hcd hU hV hdis hUV
    (subset_union_left.trans hcl)
  obtain ⟨n, hn⟩ := exists_hasJump_indicator (hfam hd) (hfam hc) hcd.symm hU hV hdis
    (hUV.trans (congrArg _ (union_comm _ _))) (subset_union_right.trans hcl)
  refine ⟨-(m * n), fun u => ?_⟩
  obtain ⟨H, hH⟩ := Surgery.exists_isCircleLift u hc.isEmbedding.continuous
  obtain ⟨H', hH'⟩ := Surgery.exists_isCircleLift u hd.isEmbedding.continuous
  let F : Fin 2 → Fin 1 → Circle → X := ![fun _ => c, fun _ => d]
  have h1 : ∀ i j, i ≠ j → ∀ k l, (range (F i k) ∩ range (F j l)).Finite := fun i j h k l => by
    have : Disjoint (range (F i k)) (range (F j l)) := by
      fin_cases i <;> fin_cases j
      exacts [absurd rfl h, hcd, hcd.symm, absurd rfl h]
    rw [this.inter_eq]
    exact finite_empty
  have h2 : ∀ p ∉ ⋃ i, ⋃ k, range (F i k), ∀ᶠ z in 𝓝 p,
      U.indicator (fun _ => (1 : ℤ)) z = U.indicator (fun _ => (1 : ℤ)) p := fun p hp => by
    have hp' : p ∉ range c ∪ range d := fun h => hp (h.elim
      (fun h => mem_iUnion₂.2 ⟨0, 0, h⟩) fun h => mem_iUnion₂.2 ⟨1, 0, h⟩)
    rcases (hUV.ge hp' : p ∈ U ∪ V) with h | h
    · exact (hU.eventually_mem h).mono fun z hz => by
        rw [indicator_of_mem hz, indicator_of_mem h]
    · exact (hV.eventually_mem h).mono fun z hz => by
        rw [indicator_of_notMem (disjoint_right.1 hdis hz),
          indicator_of_notMem (disjoint_right.1 hdis h)]
  have key := sum_jump_mul_degree_eq_zero (c := F)
    (Fin.forall_fin_two.2 ⟨hfam hc, hfam hd⟩) h1 h2 (A := ![fun _ => m, fun _ => n])
    (Fin.forall_fin_two.2 ⟨fun k θ _ => hm θ, fun k θ _ => hn θ⟩) u
    (H := ![fun _ => H, fun _ => H']) (Fin.forall_fin_two.2 ⟨fun _ => hH, fun _ => hH'⟩)
    (n := ![fun _ => Circle.degree (u.comp ⟨c, hc.isEmbedding.continuous⟩),
      fun _ => Circle.degree (u.comp ⟨d, hd.isEmbedding.continuous⟩)])
    (Fin.forall_fin_two.2 ⟨fun _ => Circle.lift_add_two_pi
        (f := u.comp ⟨c, hc.isEmbedding.continuous⟩) hH.1 hH.2,
      fun _ => Circle.lift_add_two_pi
        (f := u.comp ⟨d, hd.isEmbedding.continuous⟩) hH'.1 hH'.2⟩)
  simp only [Fin.sum_univ_two, Fin.sum_univ_one] at key
  change (m : ℤ) * _ + (n : ℤ) * _ = 0 at key
  rcases Int.units_eq_one_or m with rfl | rfl <;> rcases Int.units_eq_one_or n with rfl | rfl <;>
    simp at key ⊢ <;> linarith

end Smooth

section Closed

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

/-- Disjoint smooth circles with connected complement are independent for maps to the circle. -/
theorem eq_zero_of_forall_sum_degree {m : ℕ} {c : Fin m → Circle → X}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hp : IsPreconnected (⋃ i, range (c i))ᶜ) (hne : (⋃ i, range (c i))ᶜ.Nonempty) {r : Fin m → ℤ}
    (hr : ∀ u : C(X, Circle),
      ∑ i, r i * Circle.degree (u.comp ⟨c i, (hc i).isEmbedding.continuous⟩) = 0) : r = 0 := by
  obtain ⟨z, hz⟩ := hne
  have ha : IsAttachingFamily c z := ⟨hc, hd, hp, hz⟩
  have h := Fintype.linearIndependent_iff.1
    (FloerTheory.AbsoluteGrading.linearIndependent_circleClass ℚ ha) (fun i => (r i : ℚ))
    (LinearMap.ext fun w => ?_)
  · exact funext fun i => by exact_mod_cast h i
  · obtain ⟨u, rfl⟩ := Bruschlinsky.cls_surjective w
    have := hr u
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
      FloerTheory.AbsoluteGrading.circleClass_apply, Bruschlinsky.degree_cls]
    exact_mod_cast this

/-- **Homologous smooth circles.** On a closed Riemann surface let `c` and `d` be disjoint smooth
circles of which `c` does not separate.  Every map to the circle has, up to one sign, the same
degree on both if and only if `d` does not separate either and the two separate together. -/
theorem exists_degree_eq_iff_of_smooth {g : ℕ} (hX : IsOfType X g 0 0) {c d : Circle → X}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hd : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ d) (hcd : Disjoint (range c) (range d))
    (hcc : IsPreconnected (range c)ᶜ) :
    (∃ ε : ℤˣ, ∀ u : C(X, Circle), Circle.degree (u.comp ⟨c, hc.isEmbedding.continuous⟩) =
      ε * Circle.degree (u.comp ⟨d, hd.isEmbedding.continuous⟩)) ↔
    IsPreconnected (range d)ᶜ ∧ ¬ IsPreconnected (range c ∪ range d)ᶜ := by
  have := hX.connectedSpace
  have hne := compl_union_nonempty hc.isEmbedding.continuous hd.isEmbedding.continuous hcd
  constructor
  · rintro ⟨ε, h⟩
    constructor
    · by_contra hs
      have h1 := eq_zero_of_forall_sum_degree (c := fun _ : Fin 1 => c) (fun _ => hc)
        (fun i j h => absurd (Subsingleton.elim i j) h) (by rwa [iUnion_const])
        (by rw [iUnion_const]; exact hne.mono (compl_subset_compl.2 subset_union_left))
        (r := fun _ => 1) fun u => by
          rw [Fin.sum_univ_one, one_mul, h,
            FloerTheory.BorderedUniqueness.degree_comp_eq_zero_of_separating hX (a := ⟨d, _⟩)
              hd.isEmbedding hs, mul_zero]
      exact one_ne_zero (congrFun h1 0)
    · intro hs
      have hU : ⋃ i, range ((![c, d] : Fin 2 → Circle → X) i) = range c ∪ range d := by
        ext x
        simp [mem_iUnion, Fin.exists_fin_two]
      have h1 := eq_zero_of_forall_sum_degree (c := ![c, d]) (Fin.forall_fin_two.2 ⟨hc, hd⟩)
        (fun i j h => by
          fin_cases i <;> fin_cases j
          exacts [absurd rfl h, hcd, hcd.symm, absurd rfl h]) (hU ▸ hs) (hU ▸ hne)
        (r := ![1, -ε]) fun u => by
          rw [Fin.sum_univ_two]
          change 1 * Circle.degree (u.comp ⟨c, hc.isEmbedding.continuous⟩) +
            -(ε : ℤ) * Circle.degree (u.comp ⟨d, hd.isEmbedding.continuous⟩) = 0
          rw [h]
          ring
      exact one_ne_zero (congrFun h1 0)
  · rintro ⟨hdc, hs⟩
    obtain ⟨U, V, hU, hV, -, -, hdis, hUV, hcl⟩ := exists_sides_of_pair
      (fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩) ⟨c, hc.isEmbedding, rfl⟩
      ⟨d, hd.isEmbedding, rfl⟩ hcd hcc hdc hs
    exact exists_degree_eq_of_sides hc hd hcd hU hV hdis hUV hcl

end Closed

/-- A homeomorphism carries the degrees along a circle to those along a circle with the image of its
range, up to one sign. -/
theorem exists_degree_comp_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) {a : C(Circle, X)} {c : C(Circle, Y)} (ha : IsEmbedding a) (hc : IsEmbedding c)
    (hr : range c = h '' range a) :
    ∃ ε : ℤˣ, ∀ u : C(Y, Circle),
      Circle.degree ((u.comp (h : C(X, Y))).comp a) = ε * Circle.degree (u.comp c) := by
  have hr' : range c = range (h ∘ a) := hr.trans (range_comp h a).symm
  let ρ : Circle ≃ₜ Circle := (h.isEmbedding.comp ha).toHomeomorph.trans
    ((Homeomorph.setCongr hr'.symm).trans hc.toHomeomorph.symm)
  have hρ : ∀ z, c (ρ z) = h (a z) := fun z =>
    congrArg Subtype.val (hc.toHomeomorph.apply_symm_apply _)
  have key : ∀ u : C(Y, Circle), Circle.degree ((u.comp (h : C(X, Y))).comp a) =
      Circle.degree (ρ : C(Circle, Circle)) * Circle.degree (u.comp c) := fun u => by
    rw [mul_comm, ← Circle.degree_comp]
    exact congrArg _ (ContinuousMap.ext fun z => congrArg u (hρ z).symm)
  rcases Circle.degree_homeomorph ρ with h | h
  · exact ⟨1, fun u => by rw [key, h, Units.val_one]⟩
  · exact ⟨-1, fun u => by rw [key, h, Units.val_neg, Units.val_one]⟩

/-- **Homologous curves on a closed surface.** Let `a` and `b` be disjoint simple closed curves of a
closed surface of which `a` does not separate.  Every map to the circle has, up to one sign, the
same degree on both if and only if `b` does not separate either and the two separate together. -/
theorem exists_degree_eq_iff {X : Type*} [TopologicalSpace X] {g : ℕ} (hX : IsOfType X g 0 0)
    {a b : C(Circle, X)} (ha : IsEmbedding a) (hb : IsEmbedding b)
    (hab : Disjoint (range a) (range b)) (hac : IsPreconnected (range a)ᶜ) :
    (∃ ε : ℤˣ, ∀ u : C(X, Circle),
      Circle.degree (u.comp a) = ε * Circle.degree (u.comp b)) ↔
    IsPreconnected (range b)ᶜ ∧ ¬ IsPreconnected (range a ∪ range b)ᶜ := by
  obtain ⟨e₀⟩ := FloerAnalysis.SmallGenus.nonempty_homeomorph_standard hX
  let f := StandardModel.defect g
  obtain ⟨cs, hR, -⟩ := Manifold.exists_riemannSurface_regularLevel
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis) (contDiff_defect g) isOpen_univ
    fun q _ hq =>
      StandardModel.fderiv_defect_ne_zero ((isRegularLevelSet_standard g).mem_iff q |>.2 hq)
  let L := Manifold.levelSurface f univ
  let e : X ≃ₜ L := e₀.trans (Homeomorph.setCongr (Set.ext fun q =>
    ((isRegularLevelSet_standard g).mem_iff q).trans (and_iff_right (mem_univ q)).symm))
  have : CompactSpace (standard g) := isCompact_iff_compactSpace.1 (isCompact_standard g)
  have : CompactSpace L := (e₀.symm.trans e).compactSpace
  have hab' : Pairwise fun i j => Disjoint (range ((![e ∘ a, e ∘ b] : Fin 2 → Circle → L) i))
      (range ((![e ∘ a, e ∘ b] : Fin 2 → Circle → L) j)) := fun i j h => by
    have h1 : Disjoint (range (e ∘ a)) (range (e ∘ b)) := by
      rw [range_comp, range_comp]
      exact (disjoint_image_iff e.injective).2 hab
    fin_cases i <;> fin_cases j
    exacts [absurd rfl h, h1, h1.symm, absurd rfl h]
  obtain ⟨T, c, -, -, -, hc, hcr⟩ := exists_isotopy_smooth_circles (X := L)
    (a := ![e ∘ a, e ∘ b]) (Fin.forall_fin_two.2 ⟨e.isEmbedding.comp ha, e.isEmbedding.comp hb⟩)
    hab' isClosed_empty (fun _ => disjoint_empty _)
  let h : X ≃ₜ L := e.trans (T 1)
  have hr0 : range (c 0) = h '' range a := by
    rw [hcr 0, show ((![e ∘ a, e ∘ b] : Fin 2 → Circle → L) 0) = e ∘ a from rfl, range_comp,
      image_image]
    rfl
  have hr1 : range (c 1) = h '' range b := by
    rw [hcr 1, show ((![e ∘ a, e ∘ b] : Fin 2 → Circle → L) 1) = e ∘ b from rfl, range_comp,
      image_image]
    rfl
  have hpre : ∀ K : Set X, IsPreconnected (h '' K)ᶜ ↔ IsPreconnected Kᶜ := fun K => by
    rw [← h.image_compl, h.isInducing.isPreconnected_image]
  obtain ⟨ε, hε⟩ := exists_degree_comp_homeomorph h
    (c := ⟨c 0, (hc 0).isEmbedding.continuous⟩) ha (hc 0).isEmbedding hr0
  obtain ⟨δ, hδ⟩ := exists_degree_comp_homeomorph h
    (c := ⟨c 1, (hc 1).isEmbedding.continuous⟩) hb (hc 1).isEmbedding hr1
  have key := exists_degree_eq_iff_of_smooth (hX.of_homeomorph h) (hc 0) (hc 1)
    (by rw [hr0, hr1]; exact (disjoint_image_iff h.injective).2 hab)
    (by rw [hr0]; exact (hpre _).2 hac)
  rw [hr0, hr1, ← image_union, hpre, hpre] at key
  rw [← key]
  have hsq : ∀ η : ℤˣ, (η : ℤ) * η = 1 := fun η => by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  constructor
  · rintro ⟨η, hη⟩
    refine ⟨ε * η * δ, fun u => ?_⟩
    have h1 := hη (u.comp (h : C(X, L)))
    rw [hε, hδ] at h1
    calc _ = (ε : ℤ) * ε * Circle.degree (u.comp ⟨c 0, (hc 0).isEmbedding.continuous⟩) := by
          rw [hsq, one_mul]
      _ = _ := by
          rw [mul_assoc, h1]
          push_cast
          ring
  · rintro ⟨η, hη⟩
    refine ⟨ε * η * δ, fun u => ?_⟩
    have hu : u = (u.comp (h.symm : C(L, X))).comp (h : C(X, L)) :=
      ContinuousMap.ext fun x => congrArg u (h.symm_apply_apply x).symm
    rw [hu, hε, hδ, hη]
    push_cast
    calc _ = (ε : ℤ) * η * (δ * δ) * Circle.degree ((u.comp (h.symm : C(L, X))).comp
            ⟨c 1, (hc 1).isEmbedding.continuous⟩) := by rw [hsq]; ring
      _ = _ := by ring

/-- **Curves on a closed surface are homologous up to sign** when every map to the circle has, up to
one sign, the same degree on both. -/
theorem circleClass_eq_or_neg_iff {X : Type} [TopologicalSpace X] {g : ℕ} (hX : IsOfType X g 0 0)
    (a b : C(Circle, X)) :
    (circleClass a = circleClass b ∨ circleClass a = -circleClass b) ↔
      ∃ ε : ℤˣ, ∀ u : C(X, Circle), Circle.degree (u.comp a) = ε * Circle.degree (u.comp b) := by
  have hw : ∀ (u : C(X, Circle)) (c : C(Circle, X)),
      StableMappingClass.windingNumber u (circleClass c) = Circle.degree (u.comp c) := fun u c =>
    (StableMappingClass.windingNumber_cycleClass u c).trans (Bruschlinsky.degree_cls c u)
  have h0 : ∀ c : (singularChainComplexB ℤ X).homology 1,
      (∀ u, StableMappingClass.windingNumber u c = 0) → c = 0 := fun c h =>
    hX.eq_zero_of_forall_map_eq_zero c fun u =>
      (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)).injective
        ((h u).trans (map_zero _).symm)
  constructor
  · rintro (h | h)
    · exact ⟨1, fun u => by rw [← hw, ← hw, h, Units.val_one, one_mul]⟩
    · exact ⟨-1, fun u => by rw [← hw, ← hw, h, map_neg, Units.val_neg, Units.val_one, neg_one_mul]⟩
  · rintro ⟨ε, h⟩
    rcases Int.units_eq_one_or ε with rfl | rfl
    · refine Or.inl (sub_eq_zero.1 (h0 _ fun u => ?_))
      rw [map_sub, hw, hw, h, Units.val_one, one_mul, sub_self]
    · refine Or.inr (eq_neg_of_add_eq_zero_left (h0 _ fun u => ?_))
      rw [map_add, hw, hw, h, Units.val_neg, Units.val_one, neg_one_mul, neg_add_cancel]

/-- The two sides of a pair of curves of a closed surface that separate together and not alone. -/
theorem IsOfType.exists_sides_of_pair {X : Type*} [TopologicalSpace X] {g : ℕ}
    (hX : IsOfType X g 0 0) {a b : Set X} (ha : IsSimpleClosedCurve a) (hb : IsSimpleClosedCurve b)
    (hab : Disjoint a b) (hac : IsPreconnected aᶜ) (hbc : IsPreconnected bᶜ)
    (hsep : ¬ IsPreconnected (a ∪ b)ᶜ) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧ Disjoint U V ∧
      U ∪ V = (a ∪ b)ᶜ := by
  have := hX.t2Space
  obtain ⟨U, V, hU, hV, hUc, hVc, hd, h, -⟩ := Surface.exists_sides_of_pair (fun x => by
    obtain ⟨e, he⟩ := hX.isPlanarAt_of_closed x
    exact ⟨e.trans Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph,
      by simpa using he⟩) ha hb hab hac hbc hsep
  exact ⟨U, V, hU, hV, hUc, hVc, hd, h⟩

/-- **Homologous curves.** On a compact surface with at most one boundary circle let `a` and `b` be
disjoint simple closed curves off the boundary, of which `a` does not separate.  They are
homologous, for some direction of each, if and only if `b` does not separate either and together
they cut the surface into two pieces. -/
theorem circleClass_eq_or_neg_iff_card {S : Type} [TopologicalSpace S] {g n : ℕ}
    (hS : IsOfType S g n 0) (hn : n ≤ 1) {a b : C(Circle, S)} (ha : Injective a) (hb : Injective b)
    (ha' : ∀ z, IsPlanarAt (a z)) (hb' : ∀ z, IsPlanarAt (b z))
    (hab : Disjoint (range a) (range b)) (hac : IsPreconnected (range a)ᶜ) :
    (circleClass a = circleClass b ∨ circleClass a = -circleClass b) ↔
      IsPreconnected (range b)ᶜ ∧
        Nat.card (ConnectedComponents ↥(range a ∪ range b)ᶜ) = 2 := by
  have := hS.t2Space
  have hemb : ∀ {c : C(Circle, S)}, Injective c → IsEmbedding c := fun {c} hc =>
    (c.continuous.isClosedEmbedding hc).isEmbedding
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · rw [circleClass_eq_or_neg_iff hS, exists_degree_eq_iff hS (hemb ha) (hemb hb) hab hac]
    refine and_congr_right fun hbc => ⟨fun h => ?_, not_isPreconnected_of_card_eq_two⟩
    obtain ⟨U, V, hU, hV, hUc, hVc, hd, hUV⟩ :=
      hS.exists_sides_of_pair ⟨a, hemb ha, rfl⟩ ⟨b, hemb hb, rfl⟩ hab hac hbc h
    exact card_connectedComponents_of_eq_union hU hV hUc hVc hd hUV
  -- the surface with the hole filled
  obtain ⟨D, P, hD, -, -, hP, ⟨e⟩⟩ := id hS
  obtain rfl := Finset.card_eq_zero.1 hP
  have := hS.compactSpace
  have hY : IsOfType (standard g) g 0 0 := isOfType_of_homeomorph_standard (Homeomorph.refl _)
  have := hY.t2Space
  let ι : C(S, standard g) := ⟨Subtype.val ∘ e, continuous_subtype_val.comp e.continuous⟩
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hrange : range ι = (D 0 '' ball 0 1)ᶜ := by
    change range (Subtype.val ∘ e) = _
    rw [range_comp, e.range_coe, image_univ, Subtype.range_coe, Finset.coe_empty, union_empty]
    exact congrArg _ (iSup_unique (f := fun j => D j '' ball 0 1))
  set Δ := D 0 '' closedBall 0 1 with hΔ
  have hout : ∀ {y}, y ∉ Δ → y ∈ range ι := fun {y} hy => by
    rw [hrange]
    exact fun h => hy (image_mono ball_subset_closedBall h)
  -- planar points are off the disc
  have hoff : ∀ x : S, IsPlanarAt x → ι x ∉ Δ := by
    rintro x hx ⟨v, hv, h⟩
    refine not_isPlanarAt_of_mem_closure_compl (e x).2 (hY.isPlanarAt_of_closed _) ?_
      ((isPlanarAt_homeomorph_iff e).2 hx)
    rw [compl_compl]
    refine closure_mono (subset_union_left.trans' (subset_iUnion _ 0)) ?_
    change ι x ∈ _
    rw [← h]
    refine image_closure_subset_closure_image (hD 0).continuous (mem_image_of_mem _ ?_)
    rwa [closure_ball 0 one_ne_zero]
  have hda : Disjoint (ι '' range a) Δ := disjoint_left.2 fun _ ⟨_, ⟨z, hz⟩, h⟩ =>
    h ▸ hz ▸ hoff _ (ha' z)
  have hdb : Disjoint (ι '' range b) Δ := disjoint_left.2 fun _ ⟨_, ⟨z, hz⟩, h⟩ =>
    h ▸ hz ▸ hoff _ (hb' z)
  have hpre : ∀ {K : Set S}, Disjoint (ι '' K) Δ → (IsPreconnected (ι '' K)ᶜ ↔ IsPreconnected Kᶜ) :=
    fun hK => isPreconnected_compl_image_iff (hD 0) hι hrange hK
  have hinj : Injective (HomologicalComplex.homologyMap (singularChainMap ℤ ι) 1).hom :=
    StableMappingClass.injective_map_of_compl_disc hS hY (D 0) (hD 0) ι hι hrange
  have hra : range (ι.comp a) = ι '' range a := range_comp ι a
  have hrb : range (ι.comp b) = ι '' range b := range_comp ι b
  have hιab : Disjoint (ι '' range a) (ι '' range b) := (disjoint_image_iff hι.injective).2 hab
  rw [← hinj.eq_iff, ← hinj.eq_iff (b := -circleClass b), map_neg, map_circleClass, map_circleClass,
    circleClass_eq_or_neg_iff hY, exists_degree_eq_iff hY (hι.comp (hemb ha)) (hι.comp (hemb hb))
      (by rwa [hra, hrb]) (by rw [hra]; exact (hpre hda).2 hac), hra, hrb, hpre hdb, ← image_union,
    hpre (by rw [image_union]; exact hda.union_left hdb)]
  refine and_congr_right fun hbc => ⟨fun h => ?_, not_isPreconnected_of_card_eq_two⟩
  have key : ∀ U V : Set (standard g), IsOpen U → IsOpen V → IsConnected U → IsConnected V →
      Disjoint U V → U ∪ V = (ι '' range a ∪ ι '' range b)ᶜ → Δ ⊆ U →
        Nat.card (ConnectedComponents ↥(range a ∪ range b)ᶜ) = 2 := by
    intro U V hU hV hUc hVc hd hUV hΔU
    have hVι : V ⊆ range ι := fun y hy => hout fun h => disjoint_left.1 hd (hΔU h) hy
    have hUι : Uᶜ ⊆ range ι := fun y hy => hout fun h => hy (hΔU h)
    have hUι' : ι '' (ι ⁻¹' U)ᶜ = Uᶜ := by
      rw [← preimage_compl, image_preimage_eq_of_subset hUι]
    refine card_connectedComponents_of_eq_union (hU.preimage ι.continuous)
      (hV.preimage ι.continuous) ⟨?_, ?_⟩ ⟨?_, ?_⟩ (hd.preimage ι) ?_
    · obtain ⟨x, hx⟩ : D 0 (EuclideanSpace.single 0 1) ∈ range ι := by
        rw [hrange]
        rintro ⟨w, hw, h⟩
        rw [(hD 0).injective h] at hw
        simp at hw
      exact ⟨x, mem_preimage.2 (hx.symm ▸ hΔU ⟨_, by simp, rfl⟩)⟩
    · have h1 := (hpre (K := (ι ⁻¹' U)ᶜ) (hUι' ▸ disjoint_compl_left.mono_right hΔU)).1
      rw [hUι', compl_compl, compl_compl] at h1
      exact h1 hUc.isPreconnected
    · exact hVc.nonempty.elim fun y hy => (hVι hy).elim fun x hx =>
        ⟨x, mem_preimage.2 (hx.symm ▸ hy)⟩
    · rw [← hι.isInducing.isPreconnected_image, image_preimage_eq_of_subset hVι]
      exact hVc.isPreconnected
    · rw [← preimage_union, hUV, ← image_union, preimage_compl, preimage_image_eq _ hι.injective]
  obtain ⟨U, V, hU, hV, hUc, hVc, hd, hUV⟩ := hY.exists_sides_of_pair (a := ι '' range a)
    (b := ι '' range b) ⟨_, hι.comp (hemb ha), hra⟩ ⟨_, hι.comp (hemb hb), hrb⟩ hιab
    ((hpre hda).2 hac) ((hpre hdb).2 hbc) fun h' => h ((hpre (by
      rw [image_union]
      exact hda.union_left hdb)).1 (image_union ι _ _ ▸ h'))
  have hΔc : IsPreconnected Δ :=
    (convex_closedBall 0 1).isPreconnected.image _ (hD 0).continuous.continuousOn
  rcases hΔc.subset_or_subset hU hV hd (hUV ▸ (hda.union_left hdb).subset_compl_left) with h | h
  · exact key U V hU hV hUc hVc hd hUV h
  · exact key V U hV hU hVc hUc hd.symm (union_comm V U ▸ hUV) h

/-- **Bounding pairs are pairs of homologous curves.**  On a compact surface with at most one
boundary circle, disjoint simple closed curves `a` and `b` off the boundary form a bounding pair if
and only if they do not separate the surface, are not isotopic and are homologous, for some
direction of each. -/
theorem isBoundingPair_iff_homologous {S : Type} [TopologicalSpace S] {g n : ℕ}
    (hS : IsOfType S g n 0) (hn : n ≤ 1) {a b : C(Circle, S)} (ha : Injective a) (hb : Injective b)
    (ha' : ∀ z, IsPlanarAt (a z)) (hb' : ∀ z, IsPlanarAt (b z))
    (hab : Disjoint (range a) (range b)) :
    IsBoundingPair (range a) (range b) ↔ IsConnected (range a)ᶜ ∧
      ¬ IsotopicWithCompactSupport (range a) (range b) ∧
        (circleClass a = circleClass b ∨ circleClass a = -circleClass b) := by
  have := hS.t2Space
  have hemb : ∀ {c : C(Circle, S)}, Injective c → IsEmbedding c := fun {c} hc =>
    (c.continuous.isClosedEmbedding hc).isEmbedding
  constructor
  · rintro ⟨-, -, -, hac, hbc, hcard, hiso⟩
    exact ⟨hac, hiso, (circleClass_eq_or_neg_iff_card hS hn ha hb ha' hb' hab hac.isPreconnected).2
      ⟨hbc.isPreconnected, hcard⟩⟩
  · rintro ⟨hac, hiso, h⟩
    obtain ⟨hbc, hcard⟩ :=
      (circleClass_eq_or_neg_iff_card hS hn ha hb ha' hb' hab hac.isPreconnected).1 h
    exact ⟨⟨a, hemb ha, rfl⟩, ⟨b, hemb hb, rfl⟩, hab, hac,
      ⟨⟨a 1, fun h => disjoint_left.1 hab (mem_range_self 1) h⟩, hbc⟩, hcard, hiso⟩

end Surface
