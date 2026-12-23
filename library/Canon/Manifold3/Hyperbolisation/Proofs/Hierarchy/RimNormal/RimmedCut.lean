/-
Collared surfaces with rim circles in a part of the boundary.
-/
import Canon.Lemmas.Surface.CurveFlat
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.Disc

/-!
# Rims of collared surfaces

A collared surface whose collar keeps the boundary `B` has rim circles in `B`, each with a product
neighbourhood there. A circle of the frontier of a part `K` of `B` that passes the rim from one
side of the collar to the other makes the rim cross: near the point the rim meets the inside and
the outside of `K`.

## Main definitions and results

* `Manifold3.Hyperbolisation.IsRimmedCut C B`: the rim circles, none of them null in `B`.
* `Manifold3.Hyperbolisation.IsRimmedCut.exists_sides`: the product neighbourhood of a rim point.
* `Manifold3.Hyperbolisation.mem_closure_of_both_sides`: the rim crosses.
-/

noncomputable section

open Set Function Metric Topology Filter

namespace Manifold3.Hyperbolisation

variable {M : Type} [TopologicalSpace M]

/-- The two sides of a collar. -/
theorem collar_sides (C : Canon.TwoSidedCut M) :
    IsOpen (C.collar '' {q | 0 < q.2}) ∧ IsOpen (C.collar '' {q | q.2 < 0}) ∧
      Disjoint (C.collar '' {q | 0 < q.2}) (C.collar '' {q | q.2 < 0}) ∧
      range C.collar \ C.surface = C.collar '' {q | 0 < q.2} ∪ C.collar '' {q | q.2 < 0} := by
  refine ⟨C.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_const continuous_snd),
    C.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_snd continuous_const),
    (disjoint_image_iff C.isOpenEmbedding.injective).2 (disjoint_left.2 fun q h h' =>
      lt_asymm (show (0 : ℝ) < q.2 from h) h'), Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨⟨s, t⟩, rfl⟩, hS⟩
    rcases lt_trichotomy t 0 with h | h | h
    · exact Or.inr ⟨_, h, rfl⟩
    · exact absurd (C.collar_mem_surface_iff.2 h) hS
    · exact Or.inl ⟨_, h, rfl⟩
  · rintro _ (⟨⟨s, t⟩, h, rfl⟩ | ⟨⟨s, t⟩, h, rfl⟩)
    · exact ⟨mem_range_self _, fun hS => (ne_of_gt h) (C.collar_mem_surface_iff.1 hS)⟩
    · exact ⟨mem_range_self _, fun hS => (ne_of_lt h) (C.collar_mem_surface_iff.1 hS)⟩

/-- The collar of the surface keeps `B`, the rim in `B` consists of circles, and none of them is
null-homotopic in `B`. -/
structure IsRimmedCut (C : Canon.TwoSidedCut M) (B : Set M) : Prop where
  collar_mem : ∀ y t, C.collar (y, t) ∈ B ↔ (y : M) ∈ B
  circle : ∀ z ∈ C.surface ∩ B, ∃ e : C(Circle, M), IsEmbedding e ∧
    range e = connectedComponentIn (C.surface ∩ B) z ∧
    ∃ U, IsOpen U ∧ range e = C.surface ∩ B ∩ U
  essential : ∀ e : C(Circle, B), IsEmbedding e → (∀ u, (e u : M) ∈ C.surface) →
    ¬ e.Nullhomotopic

/-- **The product neighbourhood of a rim point**: in any neighbourhood one that the rim cuts into
two connected sides, with no other rim circle. -/
theorem IsRimmedCut.exists_sides {C : Canon.TwoSidedCut M} {B : Set M} (h : IsRimmedCut C B)
    {z : M} (hz : z ∈ C.surface ∩ B) {N : Set M} (hN : N ∈ 𝓝 z) :
    ∃ U, IsOpen U ∧ z ∈ U ∧ U ∩ B ⊆ N ∧ U ⊆ range C.collar ∧
      IsPreconnected (U ∩ B ∩ C.collar '' {q | 0 < q.2}) ∧
      IsPreconnected (U ∩ B ∩ C.collar '' {q | q.2 < 0}) ∧
      IsPreconnected (U ∩ B ∩ C.surface) ∧
      U ∩ B ∩ C.surface ⊆ connectedComponentIn (C.surface ∩ B) z := by
  obtain ⟨e, he, her, U₀, hU₀, heU⟩ := h.circle z hz
  obtain ⟨u, rfl⟩ : z ∈ range e := her ▸ mem_connectedComponentIn hz
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  have hS : ∀ u, e u ∈ C.surface ∩ B := fun u => (heU.le (mem_range_self u)).1
  let κ : ℝ × ℝ → M := fun q => C.collar (⟨e (Circle.exp q.1), (hS _).1⟩, q.2)
  have hκ : Continuous κ := C.isOpenEmbedding.continuous.comp (by fun_prop)
  have hκ0 : κ (θ, 0) = e (Circle.exp θ) := C.collar_zero _
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hκ.continuousAt.preimage_mem_nhds (hκ0 ▸ hN))
  -- an arc of the circle is a relatively open part of the rim
  set I₀ := Circle.exp '' Ioo (θ - δ) (θ + δ)
  obtain ⟨O, hO, hOI⟩ := he.isInducing.isOpen_iff.1
    (isOpenMap_circleExp _ (isOpen_Ioo (a := θ - δ) (b := θ + δ)) : IsOpen I₀)
  have hA : C.surface ∩ B ∩ (U₀ ∩ O) = e '' I₀ := by
    rw [← inter_assoc, ← heU, show I₀ = e ⁻¹' O from hOI.symm, image_preimage_eq_range_inter]
  refine ⟨C.collar '' {q | (q.1 : M) ∈ U₀ ∩ O ∧ |q.2| < δ},
    C.isOpenEmbedding.isOpenMap _ ((((hU₀.inter hO).preimage continuous_subtype_val).preimage
      continuous_fst).inter (isOpen_lt continuous_snd.abs continuous_const)),
    ⟨(⟨e (Circle.exp θ), (hS _).1⟩, 0),
      ⟨(hA.ge ⟨_, ⟨θ, ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩).2, by simpa⟩, C.collar_zero _⟩,
    ?_, image_subset_range _ _, ?_, ?_, ?_, ?_⟩
  -- every boundary point of it is `κ` of the square
  all_goals
    have hsq : ∀ q : C.surface × ℝ, (q.1 : M) ∈ U₀ ∩ O → C.collar q ∈ B →
        ∃ r ∈ Ioo (θ - δ) (θ + δ), C.collar q = κ (r, q.2) := fun ⟨s, t⟩ hs hB => by
      obtain ⟨_, ⟨r, hr, rfl⟩, hrs⟩ := hA.le ⟨⟨s.2, (h.collar_mem s t).1 hB⟩, hs⟩
      exact ⟨r, hr, congrArg C.collar (Prod.ext (Subtype.ext hrs.symm) rfl)⟩
  · rintro _ ⟨⟨q, hq, rfl⟩, hB⟩
    obtain ⟨r, hr, hqr⟩ := hsq q hq.1 hB
    rw [hqr]
    refine hball ?_
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2],
      by simpa [Real.dist_eq] using hq.2⟩
  · have : C.collar '' {q | (q.1 : M) ∈ U₀ ∩ O ∧ |q.2| < δ} ∩ B ∩ C.collar '' {q | 0 < q.2} =
        κ '' (Ioo (θ - δ) (θ + δ) ×ˢ Ioo 0 δ) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨⟨q, hq, rfl⟩, hB⟩, q', hq', hqq⟩
        obtain ⟨r, hr, hqr⟩ := hsq q hq.1 hB
        obtain rfl := C.isOpenEmbedding.injective hqq
        exact ⟨(r, q'.2), ⟨hr, hq', (abs_lt.1 hq.2).2⟩, hqr.symm⟩
      · rintro _ ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩
        exact ⟨⟨⟨_, ⟨(hA.ge ⟨_, ⟨r, hr, rfl⟩, rfl⟩).2,
          by rw [abs_of_pos ht.1]; exact ht.2⟩, rfl⟩, (h.collar_mem _ _).2 (hS _).2⟩, _, ht.1, rfl⟩
    rw [this]
    exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ hκ.continuousOn
  · have : C.collar '' {q | (q.1 : M) ∈ U₀ ∩ O ∧ |q.2| < δ} ∩ B ∩ C.collar '' {q | q.2 < 0} =
        κ '' (Ioo (θ - δ) (θ + δ) ×ˢ Ioo (-δ) 0) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨⟨q, hq, rfl⟩, hB⟩, q', hq', hqq⟩
        obtain ⟨r, hr, hqr⟩ := hsq q hq.1 hB
        obtain rfl := C.isOpenEmbedding.injective hqq
        exact ⟨(r, q'.2), ⟨hr, (abs_lt.1 hq.2).1, hq'⟩, hqr.symm⟩
      · rintro _ ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩
        exact ⟨⟨⟨_, ⟨(hA.ge ⟨_, ⟨r, hr, rfl⟩, rfl⟩).2,
          by rw [abs_of_neg ht.2]; linarith [ht.1]⟩, rfl⟩, (h.collar_mem _ _).2 (hS _).2⟩,
          _, ht.2, rfl⟩
    rw [this]
    exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ hκ.continuousOn
  · have : C.collar '' {q | (q.1 : M) ∈ U₀ ∩ O ∧ |q.2| < δ} ∩ B ∩ C.surface =
        (fun r => κ (r, 0)) '' Ioo (θ - δ) (θ + δ) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨⟨⟨s, t⟩, hq, rfl⟩, hB⟩, hs⟩
        obtain rfl := C.collar_mem_surface_iff.1 hs
        obtain ⟨r, hr, hqr⟩ := hsq (s, 0) hq.1 hB
        exact ⟨r, hr, hqr.symm⟩
      · rintro _ ⟨r, hr, rfl⟩
        exact ⟨⟨⟨_, ⟨(hA.ge ⟨_, ⟨r, hr, rfl⟩, rfl⟩).2, by simpa using hδ⟩, rfl⟩,
          (h.collar_mem _ _).2 (hS _).2⟩, C.collar_mem_surface_iff.2 rfl⟩
    rw [this]
    exact isPreconnected_Ioo.image _ (hκ.comp (by fun_prop)).continuousOn
  · rintro _ ⟨⟨⟨⟨s, t⟩, hq, rfl⟩, hB⟩, hs⟩
    obtain rfl := C.collar_mem_surface_iff.1 hs
    rw [C.collar_zero, ← her, heU]
    exact ⟨⟨s.2, (h.collar_mem s 0).1 hB⟩, hq.1.1⟩

/-- **A rim crosses a frontier circle that passes it from side to side.** -/
theorem mem_closure_of_both_sides [T2Space M] {B K Q : Set M} {C : Canon.TwoSidedCut M}
    (hchart : ∀ x : B, ∃ e : OpenPartialHomeomorph B ℂ, x ∈ e.source)
    (hK : IsClosed K) (hKB : K ⊆ B) (hQ : Q = K ∩ closure (B \ K))
    (hF : IsFrontierCrossing C Q) {z : M} (hz : z ∈ Q ∩ C.surface)
    (hinner : z ∈ closure (K \ Q)) :
    z ∈ closure ((K ∩ (C.surface ∩ B)) \ {z}) ∧ z ∈ closure ((C.surface ∩ B) \ K) := by
  obtain ⟨e, he, her, Uq, hUq, heU⟩ := hF.circle z hz.1
  have hQB : Q ⊆ B := fun x hx => hKB (hQ.le hx).1
  let e' : Circle → B := fun u => ⟨e u, hQB (heU.le (mem_range_self u)).1⟩
  have hzB : z ∈ B := hQB hz.1
  have hcurve : Surface.IsSimpleClosedCurve (range e') :=
    ⟨e', IsEmbedding.codRestrict he B _, rfl⟩
  have hze : (⟨z, hzB⟩ : B) ∈ range e' := by
    obtain ⟨u, hu⟩ : z ∈ range e := her ▸ mem_connectedComponentIn hz.1
    exact ⟨u, Subtype.ext hu⟩
  obtain ⟨φ, hzφ, hφ0, himg⟩ := hcurve.planarAt hchart hze
  -- on a part of the chart the frontier is the axis
  have hline : ∀ y ∈ φ.source, (y : M) ∈ Uq → ((y : M) ∈ Q ↔ (φ y).im = 0) := fun y hy hyU => by
    constructor
    · intro hyQ
      obtain ⟨u, hu⟩ := heU.ge ⟨hyQ, hyU⟩
      exact (himg.le ⟨y, ⟨⟨u, Subtype.ext hu⟩, hy⟩, rfl⟩).1
    · intro h0
      obtain ⟨y', ⟨⟨u, rfl⟩, hy's⟩, heq⟩ := himg.ge ⟨h0, φ.map_source hy⟩
      rw [← φ.injOn hy's hy heq]
      exact (heU.le (mem_range_self u)).1
  obtain ⟨hPo, hNo, hPN, hPNS⟩ := collar_sides C
  -- both halves of a small disc meet the rim
  have key : ∀ V : Set M, IsOpen V → z ∈ V →
      (∃ y ∈ V, y ∈ (K ∩ (C.surface ∩ B)) \ {z}) ∧ ∃ y ∈ V, y ∈ (C.surface ∩ B) \ K := by
    intro V hV hzV
    set V' := V ∩ Uq ∩ range C.collar
    have hV' : IsOpen V' := (hV.inter hUq).inter C.isOpenEmbedding.isOpen_range
    have hzV' : z ∈ V' := ⟨⟨hzV, (heU.le (her.ge (mem_connectedComponentIn hz.1))).2⟩,
      C.surface_subset_range hz.2⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
      (φ.isOpen_inter_preimage_symm (hV'.preimage continuous_subtype_val)) 0
      ⟨hφ0 ▸ φ.map_source hzφ, by
        rw [mem_preimage, mem_preimage, ← hφ0, φ.left_inv hzφ]; exact hzV'⟩
    set D := φ.source ∩ φ ⁻¹' ball 0 ε
    have hD : IsOpen D := φ.isOpen_inter_preimage isOpen_ball
    have hDV : ∀ y ∈ D, (y : M) ∈ V' := fun y hy => by
      have := (hball hy.2).2
      rwa [mem_preimage, mem_preimage, φ.left_inv hy.1] at this
    have hzD : (⟨z, hzB⟩ : B) ∈ D := ⟨hzφ, by rw [mem_preimage, hφ0]; exact mem_ball_self hε⟩
    let H : ℝ → Set B := fun s => φ.symm '' (ball 0 ε ∩ {w | 0 < s * w.im})
    have hH : ∀ s, IsPreconnected (H s) := fun s =>
      ((convex_ball 0 ε).inter (convex_halfSpace_gt
        ⟨fun x y => by simp [mul_add], fun c x => by simp; ring⟩ 0)).isPreconnected.image _
        (φ.continuousOn_symm.mono fun w hw => (hball hw.1).1)
    have hHD : ∀ s, ∀ y ∈ H s, y ∈ D ∧ (y : M) ∉ Q := by
      rintro s _ ⟨w, ⟨hw, hws⟩, rfl⟩
      have hsrc := φ.map_target (hball hw).1
      refine ⟨⟨hsrc, by rwa [mem_preimage, φ.right_inv (hball hw).1]⟩, fun hQ' => ?_⟩
      have := (hline _ hsrc (hball hw).2.1.2).1 hQ'
      rw [φ.right_inv (hball hw).1] at this
      simp [this] at hws
    have hcover : ∀ y ∈ D, (y : M) ∉ Q → y ∈ H 1 ∨ y ∈ H (-1) := fun y hy hyQ => by
      rcases lt_trichotomy (φ y).im 0 with h | h | h
      · exact Or.inr ⟨φ y, ⟨hy.2, by simpa using h⟩, φ.left_inv hy.1⟩
      · exact absurd ((hline y hy.1 (hDV y hy).1.2).2 h) hyQ
      · exact Or.inl ⟨φ y, ⟨hy.2, by simpa using h⟩, φ.left_inv hy.1⟩
    -- each half lies inside or outside
    have hside : ∀ s, (∀ y ∈ H s, (y : M) ∈ K \ Q) ∨ ∀ y ∈ H s, (y : M) ∈ B \ K := by
      intro s
      have hio : IsOpen (Subtype.val ⁻¹' (K \ Q) : Set B) := by
        have : (Subtype.val ⁻¹' (K \ Q) : Set B) = (Subtype.val ⁻¹' closure (B \ K))ᶜ := by
          ext y
          constructor
          · exact fun hy hc => hy.2 (hQ.ge ⟨hy.1, hc⟩)
          · intro hy
            exact ⟨by_contra fun hyK => hy (subset_closure ⟨y.2, hyK⟩), fun hyQ => hy (hQ.le hyQ).2⟩
        rw [this]
        exact (isClosed_closure.preimage continuous_subtype_val).isOpen_compl
      refine (isPreconnected_iff_subset_of_disjoint.1 (hH s) _ _ hio
        (hK.isOpen_compl.preimage continuous_subtype_val) (fun y hy => ?_) ?_).imp
          (fun h y hy => h hy) (fun h y hy => ⟨y.2, h hy⟩)
      · by_cases hyK : (y : M) ∈ K
        · exact Or.inl ⟨hyK, (hHD s y hy).2⟩
        · exact Or.inr hyK
      · exact eq_empty_of_forall_notMem fun y hy => hy.2.2 hy.2.1.1
    -- each half meets the rim
    have hmeet : ∀ s : ℝ, s ≠ 0 → ∃ y ∈ H s, (y : M) ∈ C.surface := by
      intro s hs
      by_contra! hno
      have hsign : (∀ y ∈ H s, (y : M) ∈ C.collar '' {q | 0 < q.2}) ∨
          ∀ y ∈ H s, (y : M) ∈ C.collar '' {q | q.2 < 0} :=
        (isPreconnected_iff_subset_of_disjoint.1 (hH s) _ _ (hPo.preimage continuous_subtype_val)
          (hNo.preimage continuous_subtype_val)
          (fun y hy => hPNS.le ⟨(hDV y (hHD s y hy).1).2, hno y hy⟩)
          (by rw [← preimage_inter, hPN.inter_eq, preimage_empty, inter_empty])).imp
            (fun h y hy => h hy) fun h y hy => h hy
      -- the axis is in the closure of the half
      have hax : ∀ y ∈ D, (y : M) ∈ Q → ∀ O : Set M, IsOpen O → (y : M) ∈ O →
          ∃ y' ∈ H s, (y' : M) ∈ O := by
        intro y hy hyQ O hO hyO
        have him : (φ y).im = 0 := (hline y hy.1 (hDV y hy).1.2).1 hyQ
        obtain ⟨η, hη, hηO⟩ := Metric.isOpen_iff.1 (φ.isOpen_inter_preimage_symm
          (hO.preimage continuous_subtype_val)) (φ y) ⟨φ.map_source hy.1, by
            rw [mem_preimage, mem_preimage, φ.left_inv hy.1]; exact hyO⟩
        obtain ⟨η', hη', hη'ε⟩ := Metric.isOpen_iff.1 isOpen_ball (φ y) hy.2
        set a := min η η' / 2
        have ha : 0 < a := half_pos (lt_min hη hη')
        have haη : a < η ∧ a < η' :=
          ⟨(half_lt_self (lt_min hη hη')).trans_le (min_le_left _ _),
            (half_lt_self (lt_min hη hη')).trans_le (min_le_right _ _)⟩
        refine ⟨φ.symm (φ y + (a * SignType.sign s : ℝ) * Complex.I), ⟨_, ⟨hη'ε ?_, ?_⟩, rfl⟩,
          (hηO ?_).2⟩
        pick_goal 2
        · show 0 < s * _
          simp only [Complex.add_im, him, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add, add_zero]
          rw [show s * (a * SignType.sign s) = a * (SignType.sign s * s) by ring, sign_mul_self]
          positivity
        all_goals
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos ha]
          rcases hs.lt_or_gt with h | h
          · simp only [sign_neg h, SignType.coe_neg_one, abs_neg, abs_one, mul_one]
            linarith [haη.1, haη.2]
          · simp only [sign_pos h, SignType.coe_one, abs_one, mul_one]
            linarith [haη.1, haη.2]
      obtain ⟨O, hO, hOD⟩ := isOpen_induced_iff.1 hD
      have hzO : z ∈ O := show (⟨z, hzB⟩ : B) ∈ Subtype.val ⁻¹' O from hOD ▸ hzD
      have hfind : ∀ P : Set M, IsOpen P → z ∈ closure (Q ∩ P) → ∃ y ∈ H s, (y : M) ∈ P :=
        fun P hP hzP => by
          obtain ⟨y, hyO, hyQ, hyP⟩ := mem_closure_iff.1 hzP O hO hzO
          exact hax ⟨y, hQB hyQ⟩ (hOD ▸ hyO : (⟨y, hQB hyQ⟩ : B) ∈ D) hyQ P hP hyP
      rcases hsign with hsg | hsg
      · obtain ⟨y, hy, hyN⟩ := hfind _ hNo (hF.both_sides z hz).2
        exact hPN.le_bot ⟨hsg y hy, hyN⟩
      · obtain ⟨y, hy, hyP⟩ := hfind _ hPo (hF.both_sides z hz).1
        exact hPN.le_bot ⟨hyP, hsg y hy⟩
    have hzQ : ∀ s, ∀ y ∈ H s, (y : M) ≠ z := fun s y hy h => (hHD s y hy).2 (h ▸ hz.1)
    obtain ⟨O, hO, hOD⟩ := isOpen_induced_iff.1 hD
    have hzO : z ∈ O := show (⟨z, hzB⟩ : B) ∈ Subtype.val ⁻¹' O from hOD ▸ hzD
    constructor
    · obtain ⟨y, hyO, hyK, hyQ⟩ := mem_closure_iff.1 hinner O hO hzO
      have : ∃ s : ℝ, s ≠ 0 ∧ (⟨y, hKB hyK⟩ : B) ∈ H s :=
        (hcover _ (hOD ▸ hyO : (⟨y, hKB hyK⟩ : B) ∈ D) hyQ).elim
          (fun h => ⟨1, one_ne_zero, h⟩) fun h => ⟨-1, neg_ne_zero.2 one_ne_zero, h⟩
      obtain ⟨s, hs, hy⟩ := this
      obtain ⟨w, hw, hwS⟩ := hmeet s hs
      have hwK := ((hside s).resolve_right fun h => (h _ hy).2 hyK) w hw
      exact ⟨w, (hDV w (hHD s w hw).1).1.1, ⟨hwK.1, hwS, w.2⟩, hzQ s w hw⟩
    · obtain ⟨y, hyO, hyB, hyK⟩ := mem_closure_iff.1 (hQ.le hz.1).2 O hO hzO
      have hyQ : y ∉ Q := fun h => hyK (hQ.le h).1
      have : ∃ s : ℝ, s ≠ 0 ∧ (⟨y, hyB⟩ : B) ∈ H s :=
        (hcover _ (hOD ▸ hyO : (⟨y, hyB⟩ : B) ∈ D) hyQ).elim
          (fun h => ⟨1, one_ne_zero, h⟩) fun h => ⟨-1, neg_ne_zero.2 one_ne_zero, h⟩
      obtain ⟨s, hs, hy⟩ := this
      obtain ⟨w, hw, hwS⟩ := hmeet s hs
      have hwK := ((hside s).resolve_left fun h => hyK (h _ hy).1) w hw
      exact ⟨w, (hDV w (hHD s w hw).1).1.1, ⟨hwS, hwK.1⟩, hwK.2⟩
  refine ⟨mem_closure_iff.2 fun V hV hzV => ?_, mem_closure_iff.2 fun V hV hzV => ?_⟩
  · obtain ⟨⟨y, h1, h2⟩, -⟩ := key V hV hzV
    exact ⟨y, h1, h2⟩
  · obtain ⟨-, y, h1, h2⟩ := key V hV hzV
    exact ⟨y, h1, h2⟩

end Manifold3.Hyperbolisation
