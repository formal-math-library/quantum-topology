import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.Openness

/-!
# Tangles with the same points

Unoriented tangles are isotopic exactly when an ambient isotopy fixed outside the slab carries
the points of one onto those of the other. A generic projection only depends on the points.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon

namespace Tangle

variable {n m : ℕ} {T T' : Tangle n m}

/-- A connected piece of a tangle lies in one component. -/
lemma exists_subset_component {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Continuous γ)
    (h : γ '' Icc 0 1 ⊆ T.image) : ∃ d, γ '' Icc 0 1 ⊆ T.curve d '' Icc 0 1 := by
  rw [image_eq_iUnion_Icc] at h
  have hmem : ∀ t : Icc (0 : ℝ) 1, ∃ d, γ t ∈ T.curve d '' Icc 0 1 := fun t =>
    mem_iUnion.1 (h ⟨t, t.2, rfl⟩)
  choose d hd using hmem
  have huniq : ∀ (t : Icc (0 : ℝ) 1) d', γ t ∈ T.curve d' '' Icc 0 1 → d t = d' := by
    intro t d' ⟨s, hs, e⟩
    obtain ⟨s', hs', e'⟩ := hd t
    exact (T.admits_curve.eq_imp _ _ s' hs' s hs (e'.trans e.symm)).1
  have hdc : IsLocallyConstant d := fun S => by
    have hclosed : ∀ R : Set T.Component, IsClosed (d ⁻¹' R) := fun R => by
      rw [show d ⁻¹' R = ⋃ l ∈ R, (fun t : Icc (0 : ℝ) 1 => γ t) ⁻¹' (T.curve l '' Icc 0 1) from
        Set.ext fun t => by
          simp only [mem_preimage, mem_iUnion]
          exact ⟨fun ht => ⟨d t, ht, hd t⟩, fun ⟨l, hl, ht⟩ => huniq t l ht ▸ hl⟩]
      exact R.toFinite.isClosed_biUnion fun l _ =>
        (isCompact_Icc.image (T.contDiff_curve l).continuous).isClosed.preimage
          (hγ.comp continuous_subtype_val)
    simpa [preimage_compl] using (hclosed Sᶜ).isOpen_compl
  refine ⟨d ⟨0, left_mem_Icc.2 zero_le_one⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have := hdc.apply_eq_of_isPreconnected (s := univ) (Subtype.preconnectedSpace
    isPreconnected_Icc).isPreconnected_univ (mem_univ ⟨t, ht⟩)
    (mem_univ ⟨0, left_mem_Icc.2 zero_le_one⟩)
  exact this ▸ hd ⟨t, ht⟩

lemma range_circle (i : Fin T.numCircles) : range (T.circle i) = T.circle i '' Icc 0 1 := by
  refine Subset.antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨t, rfl⟩
  exact ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
    by simpa using (T.periodic_circle i).sub_int_mul_eq ⌊t⌋ (x := t)⟩

/-- If an isotopy fixed outside the slab carries the points of one tangle onto those of another,
it carries each component, up to its parametrisation, onto one of the same kind. -/
theorem exists_match (ψ : AmbientIsotopy) (hfix : ∀ τ x, x 2 ∉ Ioo (0 : ℝ) 1 → ψ.toFun τ x = x)
    (h : ψ.toFun 1 '' T.image = T'.image) :
    ∃ (e : Fin T.numArcs ≃ Fin T'.numArcs) (f : Fin T.numCircles ≃ Fin T'.numCircles)
      (r : Fin T.numArcs → Bool) (s : Fin T.numCircles → Bool)
      (g : Fin T.numArcs → IntervalReparam) (k : Fin T.numCircles → CircleReparam),
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
        ψ.toFun 1 (T.arc i (if r i then 1 - t else t)) = T'.arc (e i) ((g i).toFun t)) ∧
      ∀ i t, ψ.toFun 1 (T.circle i (if s i then -t else t)) = T'.circle (f i) ((k i).toFun t) := by
  set Ψ := ψ.toFun 1
  set Φ := ψ.invFun 1
  have hΨ : ContDiff ℝ ∞ Ψ := ψ.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hΦ : ContDiff ℝ ∞ Φ := ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
  have hinj : Injective Ψ := (show LeftInverse Φ Ψ from ψ.left_inv 1).injective
  have hkeep : ∀ x, Ψ x 2 ∈ Ioo (0 : ℝ) 1 ↔ x 2 ∈ Ioo (0 : ℝ) 1 := fun x => by
    constructor <;> intro hx <;> by_contra hn
    · exact hn (hfix 1 x hn ▸ hx)
    · exact hn (by rw [hinj (hfix 1 _ hn)]; exact hx)
  -- each component goes onto one component
  have hσ : ∀ c, ∃ d, (Ψ ∘ T.curve c) '' Icc 0 1 = T'.curve d '' Icc 0 1 := by
    intro c
    have hsub : (Ψ ∘ T.curve c) '' Icc 0 1 ⊆ T'.image := by
      rw [image_comp, ← h, image_eq_iUnion_Icc]
      exact image_mono (subset_iUnion (fun c => T.curve c '' Icc (0 : ℝ) 1) c)
    obtain ⟨d, hd⟩ := exists_subset_component
      (hΨ.continuous.comp (T.contDiff_curve c).continuous) hsub
    obtain ⟨c', hc'⟩ := exists_subset_component (T := T) (γ := Φ ∘ T'.curve d)
      (hΦ.continuous.comp (T'.contDiff_curve d).continuous) (by
        rintro _ ⟨t, ht, rfl⟩
        have hm : T'.curve d t ∈ Ψ '' T.image := by
          rw [h, image_eq_iUnion_Icc]; exact mem_iUnion.2 ⟨d, t, ht, rfl⟩
        obtain ⟨x, hx, e⟩ := hm
        simpa [Φ, Ψ, ← e, ψ.left_inv] using hx)
    have hsub' : T'.curve d '' Icc 0 1 ⊆ (Ψ ∘ T.curve c') '' Icc 0 1 := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨s, hs, e⟩ := hc' ⟨t, ht, rfl⟩
      exact ⟨s, hs, by simp [e, Ψ, Φ, ψ.right_inv]⟩
    obtain rfl : c = c' := by
      obtain ⟨s, hs, e⟩ := hsub' (hd ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩)
      exact (T.admits_curve.eq_imp c c' 0 (left_mem_Icc.2 zero_le_one) s hs (hinj e).symm).1
    exact ⟨d, hd.antisymm hsub'⟩
  choose σ hσ using hσ
  have huniq : ∀ d d' : T'.Component, T'.curve d '' Icc 0 1 = T'.curve d' '' Icc 0 1 → d = d' :=
    fun d d' he => by
    obtain ⟨t, ht, e⟩ := he.le ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
    exact (T'.admits_curve.eq_imp _ _ 0 (left_mem_Icc.2 zero_le_one) t ht e.symm).1
  have hbij : Bijective σ := by
    refine ⟨fun c c' he => ?_, fun d => ?_⟩
    · obtain ⟨t, ht, e⟩ := ((hσ c).trans (he ▸ (hσ c').symm)).le
        ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
      exact (T.admits_curve.eq_imp _ _ 0 (left_mem_Icc.2 zero_le_one) t ht (hinj e).symm).1
    · have hm : T'.curve d 0 ∈ Ψ '' T.image := by
        rw [h, image_eq_iUnion_Icc]; exact mem_iUnion.2 ⟨d, 0, left_mem_Icc.2 zero_le_one, rfl⟩
      obtain ⟨x, hx, e⟩ := hm
      rw [image_eq_iUnion_Icc] at hx
      obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨u, hu, e'⟩ := (hσ c).le ⟨t, ht, rfl⟩
      exact ⟨c, (T'.admits_curve.eq_imp _ _ u hu 0 (left_mem_Icc.2 zero_le_one)
        (e'.trans e)).1⟩
  -- the kind of a component is kept
  have hend : ∀ {n m : ℕ} (R : Tangle n m) (i : Fin R.numArcs), R.arc i 0 2 ∉ Ioo (0 : ℝ) 1 :=
    fun R i => by
    have := R.arc_endpoint i 0
    simp only [Fin.val_zero, Nat.cast_zero] at this
    rw [this]
    rcases R.endpoint (i, 0) with a | a <;> simp [tangleBoundaryPoint]
  have ha : ∀ i, ∃ j, σ (.inl i) = .inl j := fun i => by
    rcases hd : σ (.inl i) with j | j
    · exact ⟨j, rfl⟩
    · obtain ⟨t, -, e⟩ := (hd ▸ hσ (.inl i)).le ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
      have hm : T'.circle j t 2 ∈ Ioo (0 : ℝ) 1 := T'.circle_mem_slab j t
      rw [show T'.circle j t = Ψ (T.arc i 0) from e, hkeep] at hm
      exact absurd hm (hend T i)
  have hc : ∀ i, ∃ j, σ (.inr i) = .inr j := fun i => by
    rcases hd : σ (.inr i) with j | j
    · obtain ⟨t, -, e⟩ := (hd ▸ hσ (.inr i)).ge ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
      have hm := (hkeep _).2 (T.circle_mem_slab i t)
      rw [show Ψ (T.circle i t) = T'.arc j 0 from e] at hm
      exact absurd hm (hend T' j)
    · exact ⟨j, rfl⟩
  choose e he using ha
  choose f hf using hc
  have hebij : Bijective e := by
    refine ⟨fun i i' h => Sum.inl.inj (hbij.1 (by rw [he, he, h])), fun j => ?_⟩
    obtain ⟨c | c, hc⟩ := hbij.2 (.inl j)
    · exact ⟨c, Sum.inl.inj ((he c).symm.trans hc)⟩
    · exact absurd ((hf c).symm.trans hc) Sum.inr_ne_inl
  have hfbij : Bijective f := by
    refine ⟨fun i i' h => Sum.inr.inj (hbij.1 (by rw [hf, hf, h])), fun j => ?_⟩
    obtain ⟨c | c, hc⟩ := hbij.2 (.inr j)
    · exact absurd ((he c).symm.trans hc) Sum.inl_ne_inr
    · exact ⟨c, Sum.inr.inj ((hf c).symm.trans hc)⟩
  -- the velocities of the carried curves do not vanish
  have hder : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ γ → ∀ t, deriv γ t ≠ 0 →
      deriv (Ψ ∘ γ) t ≠ 0 := fun {γ} hγ t hv h0 => by
    refine hv ?_
    have h1 := ((hΦ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hΨ.comp hγ).differentiable (by simp) t).hasDerivAt).deriv
    rwa [h0, map_zero, show Φ ∘ Ψ ∘ γ = γ from funext fun t => ψ.left_inv 1 _] at h1
  have harc : ∀ i, ∃ (r : Bool) (g : IntervalReparam), ∀ t ∈ Icc (0 : ℝ) 1,
      Ψ (T.arc i (if r then 1 - t else t)) = T'.arc (e i) (g.toFun t) := fun i => by
    refine exists_intervalReparam (hΨ.comp (T.contDiff_arc i)) (T'.contDiff_arc _)
      (fun t ht => hder (T.contDiff_arc i) t (T.deriv_arc_ne_zero i t ht))
      (T'.deriv_arc_ne_zero _) (fun u hu v hv huv => ?_) ((hσ (.inl i)).trans (by rw [he i]; rfl))
    obtain ⟨-, l, hl, rfl⟩ := T'.admits_curve.eq_imp (.inl (e i)) (.inl (e i)) u hu v hv huv
    simp [show l = 0 from hl]
  have hcirc : ∀ i, ∃ (r : Bool) (g : CircleReparam), ∀ t,
      Ψ (T.circle i (if r then -t else t)) = T'.circle (f i) (g.toFun t) := fun i => by
    refine exists_circleReparam (hΨ.comp (T.contDiff_circle i)) (T'.contDiff_circle _)
      (fun t => congrArg Ψ (T.periodic_circle i t)) (T'.periodic_circle _)
      (fun t => hder (T.contDiff_circle i) t (T.deriv_circle_ne_zero i t))
      (T'.deriv_circle_ne_zero _) (fun u v huv => circle_eq_imp T (hinj huv))
      (fun u v huv => circle_eq_imp T' huv) ?_
    rw [range_comp, range_circle, range_circle, ← image_comp]
    exact ((hσ (.inr i)).trans (by rw [hf i]; rfl)).le
  choose r g hg using harc
  choose s k hk using hcirc
  exact ⟨.ofBijective e hebij, .ofBijective f hfbij, r, s, g, k, hg, hk⟩
where
  circle_eq_imp {n m : ℕ} (R : Tangle n m) {i : Fin R.numCircles} {u v : ℝ}
      (h : R.circle i u = R.circle i v) : ∃ k : ℤ, v = u + k := by
    obtain ⟨-, l, -, hl⟩ := R.admits_curve.eq_imp (.inr i) (.inr i) (Int.fract u)
      ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩ (Int.fract v)
      ⟨Int.fract_nonneg v, (Int.fract_lt_one v).le⟩ (by
        show R.circle i (Int.fract u) = R.circle i (Int.fract v)
        rw [Int.fract, Int.fract]
        simpa using ((R.periodic_circle i).sub_int_mul_eq ⌊u⌋ (x := u)).trans
          (h.trans ((R.periodic_circle i).sub_int_mul_eq ⌊v⌋ (x := v)).symm))
    refine ⟨l - ⌊u⌋ + ⌊v⌋, ?_⟩
    rw [Int.fract, Int.fract] at hl
    push_cast
    linarith

/-- Unoriented tangles are isotopic exactly when an ambient isotopy fixed outside the slab carries
the points of one onto those of the other. -/
theorem isIsotopicUnoriented_iff_exists_image :
    T.IsIsotopicUnoriented T' ↔ ∃ ψ : AmbientIsotopy,
      (∀ τ x, x 2 ∉ Ioo (0 : ℝ) 1 → ψ.toFun τ x = x) ∧ ψ.toFun 1 '' T.image = T'.image := by
  constructor
  · rintro ⟨r, s, e, f, ψ, g, h, hfix, ha, hc⟩
    refine ⟨ψ, hfix, ?_⟩
    have hT : T.image = (T.reverseComponents r s).image := by
      simp only [image_eq_iUnion_Icc]
      refine iUnion_congr fun c => ?_
      rcases c with i | i
      · show T.arc i '' Icc 0 1 = (fun t => if r i then T.arc i (1 - t) else T.arc i t) '' Icc 0 1
        cases r i
        · simp
        · simp only [if_true]
          rw [← image_image (T.arc i) (fun t : ℝ => 1 - t)]
          simp
      · show T.circle i '' Icc 0 1 =
          (fun t => if s i then T.circle i (-t) else T.circle i t) '' Icc 0 1
        cases s i
        · simp
        · simp only [if_true]
          refine Subset.antisymm ?_ ?_
          · rintro _ ⟨t, ht, rfl⟩
            exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by
              simpa using (T.periodic_circle i).sub_eq t⟩
          · rw [← range_circle]
            rintro _ ⟨t, -, rfl⟩
            exact mem_range_self _
    rw [hT, image_eq_iUnion_Icc, image_iUnion, image_eq_iUnion_Icc]
    have hcover : ∀ c : (T.reverseComponents r s).Component,
        ψ.toFun 1 '' ((T.reverseComponents r s).curve c '' Icc 0 1) =
          T'.curve (e.sumCongr f c) '' Icc 0 1 := by
      rintro (i | i) <;> rw [← image_comp]
      · rw [show (ψ.toFun 1 ∘ (T.reverseComponents r s).curve (.inl i)) '' Icc 0 1 =
          (fun t => T'.arc (e i) ((g i).toFun t)) '' Icc 0 1 from image_congr (ha i)]
        rw [← image_image (T'.arc (e i))]
        congr 1
        refine Subset.antisymm (image_subset_iff.2 fun t ht => (g i).mem_Icc ht) fun t ht =>
          ⟨_, ((g i).symm).mem_Icc ht, (g i).toFun_symm t⟩
      · show (ψ.toFun 1 ∘ (T.reverseComponents r s).circle i) '' Icc 0 1 = T'.circle (f i) '' Icc 0 1
        rw [show ψ.toFun 1 ∘ (T.reverseComponents r s).circle i =
          fun t => T'.circle (f i) ((h i).toFun t) from funext (hc i)]
        refine Subset.antisymm ?_ ?_
        · rw [← range_circle]
          rintro _ ⟨t, -, rfl⟩
          exact mem_range_self _
        · rintro _ ⟨t, -, rfl⟩
          obtain ⟨u, rfl⟩ := (h i).surjective t
          refine ⟨Int.fract u, ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, ?_⟩
          have : Periodic (fun t => T'.circle (f i) ((h i).toFun t)) 1 := fun t => by
            simp only [(h i).map_add_one]
            exact T'.periodic_circle _ _
          simpa using this.sub_int_mul_eq ⌊u⌋ (x := u)
    simp only [hcover]
    exact (e.sumCongr f).surjective.iUnion_comp fun c => T'.curve c '' Icc 0 1
  · rintro ⟨ψ, hfix, h⟩
    obtain ⟨e, f, r, s, g, k, hg, hk⟩ := exists_match ψ hfix h
    refine ⟨r, s, e, f, ψ, g, k, hfix, fun i t ht => .trans (congrArg (ψ.toFun 1) ?_) (hg i t ht),
      fun i t => .trans (congrArg (ψ.toFun 1) ?_) (hk i t)⟩
    · show (if r i then T.arc i (1 - t) else T.arc i t) = _
      cases r i <;> rfl
    · show (if s i then T.circle i (-t) else T.circle i t) = _
      cases s i <;> rfl

/-- Tangles with the same points are isotopic as unoriented tangles. -/
theorem IsIsotopicUnoriented.of_image_eq (h : T.image = T'.image) : T.IsIsotopicUnoriented T' :=
  isIsotopicUnoriented_iff_exists_image.2 ⟨.refl, fun _ _ _ => rfl,
    by simp [AmbientIsotopy.refl, h]⟩

/-- Every tangle is isotopic to itself as an unoriented tangle. -/
theorem IsIsotopicUnoriented.refl (T : Tangle n m) : T.IsIsotopicUnoriented T :=
  .of_image_eq rfl

/-- Isotopy of unoriented tangles is symmetrical. -/
theorem IsIsotopicUnoriented.symm (h : T.IsIsotopicUnoriented T') :
    T'.IsIsotopicUnoriented T := by
  obtain ⟨ψ, hfix, h⟩ := isIsotopicUnoriented_iff_exists_image.1 h
  refine isIsotopicUnoriented_iff_exists_image.2 ⟨ψ.symm, fun τ x hx => ?_, ?_⟩
  · show ψ.invFun τ x = x
    conv_lhs => rw [← hfix τ x hx]
    exact ψ.left_inv τ x
  · rw [← h, ← image_comp]
    simp [AmbientIsotopy.symm, comp_def, ψ.left_inv]

/-- Isotopy of unoriented tangles is transitive. -/
theorem IsIsotopicUnoriented.trans {T'' : Tangle n m} (h : T.IsIsotopicUnoriented T')
    (h' : T'.IsIsotopicUnoriented T'') : T.IsIsotopicUnoriented T'' := by
  obtain ⟨φ, hφ, e⟩ := isIsotopicUnoriented_iff_exists_image.1 h
  obtain ⟨ψ, hψ, e'⟩ := isIsotopicUnoriented_iff_exists_image.1 h'
  refine isIsotopicUnoriented_iff_exists_image.2 ⟨φ.trans ψ, fun τ x hx => ?_, ?_⟩
  · show ψ.toFun τ (φ.toFun τ x) = x
    rw [hφ τ x hx, hψ τ x hx]
  · rw [← e', ← e, ← image_comp]
    rfl

/-- Forgetting the directions, isotopic tangles are isotopic. -/
theorem IsIsotopic.isIsotopicUnoriented (h : T.IsIsotopic T') : T.IsIsotopicUnoriented T' := by
  obtain ⟨e, f, ψ, g, k, hfix, ha, hc⟩ := h
  exact ⟨fun _ => false, fun _ => false, e, f, ψ, g, k, hfix, fun i t ht => ha i t ht,
    fun i t => hc i t⟩

/-- Genericity of the projection only depends on the points of a tangle. -/
theorem IsGeneric.of_image_eq (hT : T.IsGeneric) (h : T.image = T'.image) : T'.IsGeneric := by
  obtain ⟨e, f, r, s, g, k, hg, hk⟩ := exists_match (T := T') (T' := T) .refl
    (fun _ _ _ => rfl) (by simp [AmbientIsotopy.refl, h])
  rw [isGeneric_iff_isGenericOff] at hT ⊢
  -- each parameter of `T'` is one of `T` with a proportional velocity
  have key : ∀ p : T'.Component × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → ∃ q : T.Component × ℝ,
      q.2 ∈ Icc (0 : ℝ) 1 ∧ T'.curve p.1 p.2 = T.curve q.1 q.2 ∧
        ∃ a : ℝ, a ≠ 0 ∧ deriv (T'.curve p.1) p.2 = a • deriv (T.curve q.1) q.2 := by
    rintro ⟨i | i, t⟩ ht
    · obtain ⟨φ, hφ, hφI, hφe⟩ : ∃ φ : ℝ → ℝ, Differentiable ℝ φ ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧
          ∀ u ∈ Icc (0 : ℝ) 1, T'.arc i u = T.arc (e i) (φ u) := by
        have hd : Differentiable ℝ (g i).toFun := (g i).differentiable
        cases hr : r i
        · exact ⟨_, hd, fun u hu => (g i).mem_Icc hu,
            fun u hu => by simpa [hr, AmbientIsotopy.refl] using hg i u hu⟩
        · refine ⟨fun u => (g i).toFun (1 - u), hd.comp (differentiable_id.const_sub 1),
            fun u hu => (g i).mem_Icc ⟨by linarith [hu.2], by linarith [hu.1]⟩, fun u hu => ?_⟩
          simpa [hr, AmbientIsotopy.refl] using
            hg i (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hd : deriv (T'.arc i) t = deriv φ t • deriv (T.arc (e i)) (φ t) := by
        have h1 := (((T.contDiff_arc (e i)).differentiable (by simp) (φ t)).hasDerivAt.scomp t
          (hφ t).hasDerivAt).hasDerivWithinAt (s := Icc 0 1)
        have h2 := h1.congr (f₁ := T'.arc i) hφe (hφe t ht)
        rw [← ((T'.contDiff_arc i).differentiable (by simp) t).derivWithin
          (uniqueDiffOn_Icc zero_lt_one t ht), h2.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      exact ⟨(.inl (e i), φ t), hφI ht, hφe t ht, deriv φ t,
        fun h0 => T'.deriv_arc_ne_zero i t ht (by rw [hd, h0, zero_smul]), hd⟩
    · obtain ⟨φ, hφ, hφe⟩ : ∃ φ : ℝ → ℝ, Differentiable ℝ φ ∧
          ∀ u, T'.circle i u = T.circle (f i) (φ u) := by
        have hd : Differentiable ℝ (k i).toFun := (k i).differentiable
        cases hs : s i
        · exact ⟨_, hd, fun u => by simpa [hs, AmbientIsotopy.refl] using hk i u⟩
        · refine ⟨fun u => (k i).toFun (-u), hd.comp differentiable_neg, fun u => ?_⟩
          simpa [hs, AmbientIsotopy.refl] using hk i (-u)
      have hd : deriv (T'.circle i) t =
          deriv φ t • deriv (T.circle (f i)) (φ t - ⌊φ t⌋) := by
        rw [← deriv_comp_sub_const, show (fun u => T.circle (f i) (u - ⌊φ t⌋)) = T.circle (f i)
          from funext fun u => by simpa using (T.periodic_circle (f i)).sub_int_mul_eq ⌊φ t⌋,
          funext hφe]
        exact (((T.contDiff_circle (f i)).differentiable (by simp) (φ t)).hasDerivAt.scomp t
          (hφ t).hasDerivAt).deriv
      refine ⟨(.inr (f i), φ t - ⌊φ t⌋), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_,
        deriv φ t, fun h0 => T'.deriv_circle_ne_zero i t (by rw [hd, h0, zero_smul]), hd⟩
      show T'.circle i t = T.circle (f i) (φ t - ⌊φ t⌋)
      rw [hφe]
      simpa only [mul_one] using ((T.periodic_circle (f i)).sub_int_mul_eq ⌊φ t⌋).symm
  refine ⟨fun c t ht _ => ?_, fun p q hp hq _ hm hne => ?_,
    fun p q r hp hq hr _ h₁ h₂ => ?_⟩
  · obtain ⟨q, hq, -, a, ha, hd⟩ := key (c, t) ht
    rw [hd, map_smul]
    exact smul_ne_zero ha (hT.immersed q.1 q.2 hq (notMem_empty _))
  · obtain ⟨p', hp', ep, a, ha, dp⟩ := key p hp
    obtain ⟨q', hq', eq', b, hb, dq⟩ := key q hq
    rw [ep, eq'] at hm hne
    have := hT.transverse p' q' hp' hq' (fun h => h.1.elim) hm hne
    rw [dp, dq, map_smul, map_smul]
    simp only [Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this ⊢
    refine fun h0 => this (mul_left_cancel₀ (mul_ne_zero ha hb) ?_)
    linear_combination h0
  · obtain ⟨p', hp', ep, -⟩ := key p hp
    obtain ⟨q', hq', eq', -⟩ := key q hq
    obtain ⟨r', hr', er, -⟩ := key r hr
    rw [ep, eq'] at h₁
    rw [ep, er] at h₂
    rw [ep, eq', er]
    exact hT.double p' q' r' hp' hq' hr' (fun h => h.1.elim) h₁ h₂

end Tangle

end Canon
