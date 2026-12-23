/-
Linear maps on the skein module of a marked surface from linear maps on relative skein modules.
-/
import Canon.Lemmas.Skein.MarkedRetraction
import Canon.Lemmas.MixedLemmas.Skein.LinkClass
import Canon.Lemmas.MixedLemmas.Skein.Proofs.UntwistedEnds

/-!
# Linear maps on the skein module of a marked surface from linear maps on relative skein modules

The class of a link of a marked surface in the relative skein module of its ends respects isotopies,
the skein relation and the relation removing a trivial knot.  So linear maps on the relative skein
modules of the standard ends over the marked points give a linear map on the skein module of the
marked surface.

## Main results

* `MixedLemmas.Skein.exists_hasDirectedEnds`: the ends of a link of a marked surface can be directed.
* `MixedLemmas.Skein.IsLinkClass.isotopicB`: isotopic links have the same class.
* `MixedLemmas.Skein.exists_linearMap_of_fibreEnds`: linear maps on the skein module of a marked
  surface.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function _root_.Skein Skein.RelFibred Skein.MarkedBridge

noncomputable section

namespace MixedLemmas.Skein

/-- The derivative of a function on the interval `[-1, 1]` composed with a reflection. -/
theorem derivWithin_comp_sign (f : ℝ → ℝ) {g : ℝ} (hg : |g| = 1) (p : ℝ) :
    derivWithin (fun t => f (g * t)) (Icc (-1) 1) p =
      g * derivWithin f (Icc (-1) 1) (g * p) := by
  rcases eq_or_eq_neg_of_abs_eq hg with rfl | rfl
  · simp only [one_mul]
  · simp only [neg_mul, one_mul, derivWithin_comp_neg, Set.neg_Icc, neg_neg]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F} {r k n m : ℕ}
  {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

/-- **The ends of a link of a marked surface can be directed.**  After reflections of some of the
rectangles in their middle lines the ends of all rectangles run along the boundary of the surface in
the direction of the end charts. -/
theorem exists_hasDirectedEnds (hκ : IsEndCharts o B κ) {b : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} (h : IsMarkedLinkParam (𝓡∂ 2) B b a) :
    ∃ g : Fin m → ℝ, (∀ j, |g j| = 1) ∧ HasDirectedEnds κ fun j q => a j (q.1, g j * q.2) := by
  have hj : ∀ j, ∃ g : ℝ, |g| = 1 ∧
      (∀ i, ∀ p ∈ Icc (-1 : ℝ) 1, (a j (0, p)).1 ∈ (κ i).source →
        g * derivWithin (fun t => (κ i (a j (0, t)).1).1 1) (Icc (-1) 1) p < 0) ∧
      ∀ i, ∀ p ∈ Icc (-1 : ℝ) 1, (a j (1, p)).1 ∈ (κ i).source →
        0 < g * derivWithin (fun t => (κ i (a j (1, t)).1).1 1) (Icc (-1) 1) p := fun j => by
    have hg : IsRectBand (𝓡∂ 2) (a j) := ⟨h.1.2.1 j, h.1.2.2.1 j, fun p hp q hq hpq =>
      (h.1.2.2.2.1 j j p hp q hq hpq).2, h.1.2.2.2.2.1 j⟩
    have key := fun {i₀ i₁ : Fin r} {s₀ s₁ : ℝ} (h₀ : s₀ ∈ Icc (-1 : ℝ) 1)
      (h₁ : s₁ ∈ Icc (-1 : ℝ) 1) hx₀ hx₁ =>
        (hκ.isUntwistedBand_iff hg (h.2.1 j) (i₀ := i₀) (i₁ := i₁) h₀ h₁ hx₀ hx₁).1 (h.2.2.2 j)
    have hmark : ∀ s ∈ ({0, 1} : Set ℝ), ∃ i, ∃ p ∈ Icc (-1 : ℝ) 1, (a j (s, p)).1 ∈ (κ i).source :=
      fun s hs => by
        obtain ⟨⟨s', p⟩, ⟨hp, rfl, hB⟩, -⟩ := h.2.2.1 j s hs
        rw [← hκ.range_eq] at hB
        obtain ⟨i, hi⟩ := hB
        exact ⟨i, p, hp.2, hi ▸ hκ.symm_mem _ _⟩
    obtain ⟨i₀, p₀, hp₀, hx₀⟩ := hmark 0 (Or.inl rfl)
    obtain ⟨i₁, p₁, hp₁, hx₁⟩ := hmark 1 (Or.inr rfl)
    have k₀ := key hp₀ hp₁ hx₀ hx₁
    rcases lt_or_gt_of_ne (right_ne_zero_of_mul k₀.ne) with hd | hd
    · refine ⟨-1, by norm_num, fun i p hp hx => ?_, fun i p hp hx => ?_⟩
      · have := pos_of_mul_neg_left (key hp hp₁ hx hx₁) hd.le
        linarith
      · have := neg_of_mul_neg_right (key hp₀ hp hx₀ hx) (pos_of_mul_neg_left k₀ hd.le).le
        linarith
    · refine ⟨1, by norm_num, fun i p hp hx => ?_, fun i p hp hx => ?_⟩
      · have := neg_of_mul_neg_left (key hp hp₁ hx hx₁) hd.le
        linarith
      · have := pos_of_mul_neg_right (key hp₀ hp hx₀ hx) (neg_of_mul_neg_left k₀ hd.le).le
        linarith
  choose g hg h0 h1 using hj
  have hgI : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, g j * t ∈ Icc (-1 : ℝ) 1 := fun j t ht => by
    rw [mem_Icc, ← abs_le, abs_mul, hg j, one_mul]
    exact abs_le.2 ht
  refine ⟨g, hg, fun x i p hp hx => ?_⟩
  rcases x with j | j
  · have e := derivWithin_comp_sign (fun t => (κ i (a j (0, t)).1).1 1) (g := -g j)
      (by rw [abs_neg, hg]) p
    simp only [neg_mul, ← mul_neg] at e
    have h2 := h0 j i (g j * -p) (hgI j _ ⟨neg_le_neg hp.2, neg_le.1 hp.1⟩) hx
    refine (neg_pos.2 h2).trans_eq (Eq.trans ?_ e.symm)
    exact (mul_neg _ _).symm
  · exact (h1 j i (g j * p) (hgI j p hp) hx).trans_eq
      (derivWithin_comp_sign (fun t => (κ i (a j (1, t)).1).1 1) (hg j) p).symm

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  [T2Space F] in
/-- Rectangles reflected in their middle lines sweep out the same set. -/
theorem arcSet_comp_sign (a : Fin m → ℝ × ℝ → F × ℝ) {g : Fin m → ℝ} (hg : ∀ j, |g j| = 1) :
    arcSet (fun j q => a j (q.1, g j * q.2)) = arcSet a := by
  have hgt : ∀ j t, |t| ≤ 1 → |g j * t| ≤ 1 := fun j t ht => by rwa [abs_mul, hg j, one_mul]
  ext x
  constructor
  · rintro ⟨j, s, t, h0, h1, ht, rfl⟩
    exact ⟨j, s, g j * t, h0, h1, hgt j t ht, rfl⟩
  · rintro ⟨j, s, t, h0, h1, ht, rfl⟩
    refine ⟨j, s, g j * t, h0, h1, hgt j t ht, ?_⟩
    change a j (s, g j * (g j * t)) = _
    rw [← mul_assoc, ← abs_mul_abs_self, hg j, one_mul, one_mul]

variable (hκ : IsEndCharts o B κ) {c : F → ℝ} (hc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ c)
  (hc1 : ∀ i, ∀ y ∈ Icc (-1 : ℝ) 1, c ((κ i).symm (halfPoint 0 y)) = i) {R : Type*} [CommRing R]
  {A : Rˣ}

/-- **Moving links of a marked surface keep their class** for a short time. -/
theorem exists_eventually_isLinkClass {b : ℝ → Fin n → ℝ × ℝ → F × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → F × ℝ} (hs : IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b a)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsMarkedLinkParam (𝓡∂ 2) B (b u) (a u)) {u₀ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) :
    ∃ x : StandardSkein o κ R A, ∀ᶠ u in 𝓝[Icc 0 1] u₀,
      IsLinkClass hκ hc hc1 (bandSystemSet (b u) (a u)) x := by
  obtain ⟨g, hg, hd⟩ := exists_hasDirectedEnds hκ (h u₀ hu₀)
  obtain ⟨x, hx⟩ := ((IsEndFamily.of_isMarkedLinkParam hs h).comp_sign hg).exists_isLinkClass
    hκ hc hc1 (R := R) (A := A) hu₀ hd
  refine ⟨x, hx.mono fun u hu => ?_⟩
  rwa [arcSet_comp_sign _ hg, ← bandSystemSet_eq_bandSet_union_arcSet] at hu

/-- Every link of the marked surface has a class. -/
theorem exists_isLinkClass (L : MarkedLink (𝓡∂ 2) B) :
    ∃ x : StandardSkein o κ R A, IsLinkClass hκ hc hc1 L.1 x := by
  obtain ⟨L, n, m, b, a, h, rfl⟩ := L
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨x, hx⟩ := exists_eventually_isLinkClass hκ hc hc1 (R := R) (A := A)
    (TangleStack.isSmoothBandDeformation_const h.1) (fun _ _ => h) h0
  exact ⟨x, hx.self_of_nhdsWithin h0⟩

/-- Isotopic links of the marked surface have the same class. -/
theorem IsLinkClass.isotopicB {L L' : MarkedLink (𝓡∂ 2) B} (h : L.IsotopicB L')
    {x : StandardSkein o κ R A} (hx : IsLinkClass hκ hc hc1 L.1 x) :
    IsLinkClass hκ hc hc1 L'.1 x := by
  obtain ⟨n, m, b, a, hs, hp, h0, h1⟩ := h
  obtain ⟨y, hy, hy'⟩ := isPreconnected_Icc.induction₂ (s := Icc (0 : ℝ) 1)
    (fun u u' => ∃ x : StandardSkein o κ R A, IsLinkClass hκ hc hc1 (bandSystemSet (b u) (a u)) x ∧
      IsLinkClass hκ hc hc1 (bandSystemSet (b u') (a u')) x)
    (fun u hu => by
      obtain ⟨x, hx⟩ := exists_eventually_isLinkClass hκ hc hc1 (R := R) (A := A) hs hp hu
      exact hx.mono fun u' hu' => ⟨x, hx.self_of_nhdsWithin hu, hu'⟩)
    (fun u v w _ _ _ ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩ =>
      ⟨x, hx, (hx'.unique hκ hc hc1 hy).symm ▸ hy'⟩)
    (fun u v _ _ ⟨x, hx, hx'⟩ => ⟨x, hx', hx⟩) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  rw [← h0] at hy
  rw [h1, hx.unique hκ hc hc1 hy]
  exact hy'

/-- **The skein relation in the relative skein module of the ends.** -/
theorem exists_isLinkClass_of_isSkeinTriple {Lp L0 Li : MarkedLink (𝓡∂ 2) B}
    (h : MarkedLink.IsSkeinTriple o Lp L0 Li) :
    ∃ (k : ℕ) (β : Fin k → Fin r)
      (yp y0 yi : Directed.RelSkeinModule (thickenedOrientation o) univ (fibreEnds κ β) R A),
      yp = (A : R) • y0 + ((A⁻¹ : Rˣ) : R) • yi ∧ IsLinkClass hκ hc hc1 Lp.1 ⟨k, β, yp⟩ ∧
        IsLinkClass hκ hc hc1 L0.1 ⟨k, β, y0⟩ ∧ IsLinkClass hκ hc hc1 Li.1 ⟨k, β, yi⟩ := by
  obtain ⟨e0, ei⟩ := h.inter_boundary_eq
  obtain ⟨φ, hφ, ⟨n, m, b, a, hp, hLp, hover, hunder⟩, hrest⟩ := h
  obtain ⟨x0, hx0⟩ := exists_isLinkClass hκ hc hc1 (R := R) (A := A) L0
  obtain ⟨xi, hxi⟩ := exists_isLinkClass hκ hc hc1 (R := R) (A := A) Li
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨g, hg, hd⟩ := exists_hasDirectedEnds hκ hp
  have hfam := (IsEndFamily.of_isMarkedLinkParam (TangleStack.isSmoothBandDeformation_const hp.1)
    fun _ _ => hp).comp_sign hg
  obtain ⟨k, σ, β, ψ, ε, hε, -, hF⟩ := hfam.exists_isEndFrame hκ h0 hd
  have hF := hF 0 (Metric.mem_ball_self hε) h0
  have hp' := isRelLinkParam_bandEnd (hfam.isBandSystem 0 h0) σ
  have hset : Lp.1 = bandSet b ∪ arcSet fun j q => a j (q.1, g j * q.2) := by
    rw [hLp, bandSystemSet_eq_bandSet_union_arcSet, arcSet_comp_sign _ hg]
  have hL : Directed.IsRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ _ Lp.1 := ⟨_, _, _, _, hp', hset⟩
  have hL0 := hx0.isRelLink hκ hc hc1 hF hL e0.symm
  have hLi := hxi.isRelLink hκ hc hc1 hF hL ei.symm
  have hstrip : ∀ σ, IsArcCrossStrip a φ σ →
      IsArcCrossStrip (fun j q => a j (q.1, g j * q.2)) φ σ := by
    rintro σ ⟨j, t₀, c, e, hc, he, h⟩
    refine ⟨j, t₀, c, g j * e, hc, by rw [abs_mul, hg, he, one_mul], fun t ht s hs => ?_⟩
    obtain ⟨h1, h2, h3⟩ := h t ht s hs
    refine ⟨h1, h2, ?_⟩
    change a j (_, g j * (g j * e * s)) = _
    rw [← h3, ← mul_assoc, ← mul_assoc, ← abs_mul_abs_self, hg j, one_mul, one_mul]
  have htriple : Directed.IsRelSkeinTriple (thickenedOrientation o) univ _ Lp.1 L0.1 Li.1 :=
    ⟨hL0, hLi, φ, hφ, by rw [interior_univ]; exact subset_univ _, ⟨n, m, b, _, hp', hset,
      hover.imp_right (hstrip _), hunder.imp_right (hstrip _)⟩, hrest⟩
  refine ⟨k, β, _, _, _, ?_, ⟨_, _, _, _, _, _, hF, hL, rfl⟩, ⟨_, _, _, _, _, _, hF, hL0, rfl⟩,
    ⟨_, _, _, _, _, _, hF, hLi, rfl⟩⟩
  rw [Directed.RelSkeinModule.mk_eq_of_isRelSkeinTriple _ _ _ _ _ htriple, map_add,
    map_smul, map_smul]

/-- The relation removing a trivial framed knot in the relative skein module of the ends. -/
theorem exists_isLinkClass_of_isTrivialUnion {L L' : MarkedLink (𝓡∂ 2) B}
    (h : MarkedLink.IsTrivialUnion o L L') :
    ∃ (k : ℕ) (β : Fin k → Fin r)
      (y y' : Directed.RelSkeinModule (thickenedOrientation o) univ (fibreEnds κ β) R A),
      y' = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • y) ∧
        IsLinkClass hκ hc hc1 L.1 ⟨k, β, y⟩ ∧ IsLinkClass hκ hc hc1 L'.1 ⟨k, β, y'⟩ := by
  have e := h.inter_boundary_eq
  obtain ⟨φ, hφ, hrest⟩ := h
  obtain ⟨x, k, β, H, ζ, ψ, θ, hF, hL, -⟩ := exists_isLinkClass hκ hc hc1 (R := R) (A := A) L
  obtain ⟨x', hx'⟩ := exists_isLinkClass hκ hc hc1 (R := R) (A := A) L'
  have hL' := hx'.isRelLink hκ hc hc1 hF hL e.symm
  refine ⟨k, β, _, _, ?_, ⟨_, _, _, _, _, _, hF, hL, rfl⟩, ⟨_, _, _, _, _, _, hF, hL', rfl⟩⟩
  rw [Directed.RelSkeinModule.mk_eq_of_isRelTrivialUnion _ _ _ _ _ ⟨hL, hL', φ, hφ, by
    rw [interior_univ]; exact subset_univ _, hrest⟩, map_neg, map_smul]

/-- **Linear maps on the skein module of a marked surface.**  Linear maps on the relative skein
modules of the standard ends give a linear map on the skein module of the marked surface, whose
value on a link is that on its class. -/
theorem exists_linearMap_isLinkClass {N : Type*} [AddCommGroup N] [Module R N]
    (f : ∀ (k : ℕ) (β : Fin k → Fin r),
      Directed.RelSkeinModule (thickenedOrientation o) univ (fibreEnds κ β) R A →ₗ[R] N) :
    ∃ g : MarkedSkeinModule o B R A →ₗ[R] N,
      ∀ (L : MarkedLink (𝓡∂ 2) B) (x : StandardSkein o κ R A),
        IsLinkClass hκ hc hc1 L.1 x → g (MarkedSkeinModule.mk o R A L) = f x.1 x.2.1 x.2.2 := by
  choose x hx using exists_isLinkClass hκ hc hc1 (R := R) (A := A)
  have hx' : ∀ L y, IsLinkClass hκ hc hc1 L.1 y → x L = y := fun L y hy =>
    (hx L).unique hκ hc hc1 hy
  refine (MarkedSkeinModule.exists_lift o R A (fun L => f (x L).1 (x L).2.1 (x L).2.2)
    (fun L L' h => by rw [hx' L' _ ((hx L).isotopicB hκ hc hc1 h)]) (fun Lp L0 Li h => ?_)
    fun L L' h => ?_).imp fun g hg L y hy => by rw [hg, hx' L y hy]
  · obtain ⟨k, β, yp, y0, yi, hy, hp, h0, hi⟩ :=
      exists_isLinkClass_of_isSkeinTriple hκ hc hc1 (R := R) (A := A) h
    rw [hx' Lp _ hp, hx' L0 _ h0, hx' Li _ hi]
    simp only [hy, map_add, map_smul]
  · obtain ⟨k, β, y, y', hy, h1, h2⟩ :=
      exists_isLinkClass_of_isTrivialUnion hκ hc hc1 (R := R) (A := A) h
    rw [hx' L _ h1, hx' L' _ h2]
    simp only [hy, map_neg, map_smul, neg_smul]

include hκ in
/-- The standard ends are ends over the marked points. -/
theorem isEndFrame_fibreEnds {β : Fin k → Fin r} (hβ : Monotone β) :
    IsEndFrame B κ β (fun e => (e : ℝ) + 1) (fibreEnds κ β) (fun _ t => t) fun _ t => t := by
  refine ⟨hβ, fun e e' he _ => ?_, isFramedPoints_fibreEnds hκ β, fun e => ⟨isSubArcParam_id,
    isSubArcParam_id, fun _ _ => rfl, 0, by norm_num, rfl, Or.inl (by norm_num),
    Or.inl (by norm_num), fun t ht hB => ?_⟩⟩
  · exact add_lt_add_left (Nat.cast_lt.2 he) 1
  · rw [← hκ.range_eq] at hB
    obtain ⟨i, hi⟩ := hB
    exact (hκ.eq_of_symm_eq hi).2.symm

/-- On the relative skein module of the standard ends the class is an automorphism. -/
theorem exists_linearEquiv_fibreEnds {β : Fin k → Fin r} (hβ : Monotone β) :
    ∃ e : Directed.RelSkeinModule (thickenedOrientation o) univ (fibreEnds κ β) R A ≃ₗ[R]
      Directed.RelSkeinModule (thickenedOrientation o) univ (fibreEnds κ β) R A,
      (isEndFrame_fibreEnds hκ hβ).linearMap hκ hc hc1 R A = e := by
  have hF := isEndFrame_fibreEnds hκ hβ
  obtain ⟨Θ, hΘ, hΘo⟩ := exists_diffeomorph_standardHeights o hβ hc hF.increasing
  have hV : ∀ e, ∀ t ∈ Icc (-1 : ℝ) 1, Θ (fibreEnds κ β e t) = fibreEnds κ β e t := fun e t ht => by
    rw [hΘ]
    exact standardHeights_apply hβ hc1 hF.increasing e ht
  have hV' : ∀ e, ∀ t ∈ Icc (-1 : ℝ) 1, Θ.symm (fibreEnds κ β e t) = fibreEnds κ β e t :=
    fun e t ht => (congrArg Θ.symm (hV e t ht)).symm.trans (Θ.symm_apply_apply _)
  obtain ⟨f, hf⟩ :=
    Directed.RelSkeinModule.exists_linearMap_image_diffeomorph (thickenedOrientation o) Θ hΘo
    hV R A
  obtain ⟨g, hg⟩ :=
    Directed.RelSkeinModule.exists_linearMap_image_diffeomorph (thickenedOrientation o)
    Θ.symm hΘo.diffeomorph_symm hV' R A
  have hgf : g ∘ₗ f = LinearMap.id := Directed.RelSkeinModule.hom_ext fun L hL => by
    rw [LinearMap.comp_apply, hf L hL, hg _ (hL.image_diffeomorph Θ hV), ← image_comp,
      show Θ.symm ∘ Θ = id from funext Θ.symm_apply_apply, image_id, LinearMap.id_apply]
  have hfg : f ∘ₗ g = LinearMap.id := Directed.RelSkeinModule.hom_ext fun L hL => by
    rw [LinearMap.comp_apply, hg L hL, hf _ (hL.image_diffeomorph Θ.symm hV'), ← image_comp,
      show Θ ∘ Θ.symm = id from funext Θ.apply_symm_apply, image_id, LinearMap.id_apply]
  let e : Directed.RelSkeinModule (thickenedOrientation o) univ (fibreEnds κ β) R A ≃ₗ[R]
    Directed.RelSkeinModule (thickenedOrientation o) univ (fibreEnds κ β) R A :=
    LinearEquiv.ofLinearMap f g hfg hgf
  refine ⟨e.trans (subArcEquiv _ (isFramedPoints_fibreEnds hκ β) hF.isSubArcParam R A).symm,
    Directed.RelSkeinModule.hom_ext fun L hL => ?_⟩
  obtain ⟨n, m, b, a, hp, rfl⟩ := hL
  obtain ⟨ν, hν, -, hset⟩ := hp.exists_isSubBandParam hF.isFramedPoints hF.isSubArcParam
    (ξ' := fibreEnds κ β) fun e t ht => rfl
  obtain ⟨_, h⟩ := hF.isEndClass_linearMap hκ hc hc1 (R := R) (A := A) hp hν
  rw [hset fun _ => ⟨rfl, rfl⟩, ← hΘ] at h
  rw [LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.eq_symm_apply]
  exact h.trans (hf _ ⟨n, m, b, a, hp, rfl⟩).symm

include hκ in
/-- **Linear maps on the skein module of a marked surface.**  Linear maps on the relative skein
modules of the standard ends over the marked points give a linear map on the skein module of the
marked surface with the same values on the links which have standard ends. -/
theorem exists_linearMap_of_fibreEnds [SigmaCompactSpace F] {N : Type*} [AddCommGroup N]
    [Module R N] (f : ∀ (k : ℕ) (β : Fin k → Fin r),
      Directed.RelSkeinModule (thickenedOrientation o) univ (fibreEnds κ β) R A →ₗ[R] N) :
    ∃ g : MarkedSkeinModule o B R A →ₗ[R] N, ∀ (k : ℕ) (β : Fin k → Fin r), Monotone β →
      ∀ L : MarkedLink (𝓡∂ 2) B, Directed.IsRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ (fibreEnds κ β) L.1 →
        g (MarkedSkeinModule.mk o R A L) = f k β (Directed.RelSkeinModule.mk _ univ _ R A L.1) := by
  obtain ⟨c, hc, hc1⟩ := hκ.exists_number
  choose e he using fun (k : ℕ) (β : Fin k → Fin r) (hβ : Monotone β) =>
    exists_linearEquiv_fibreEnds hκ hc hc1 (R := R) (A := A) hβ
  classical
  obtain ⟨g, hg⟩ := exists_linearMap_isLinkClass hκ hc hc1 (R := R) (A := A) fun k β =>
    if hβ : Monotone β then f k β ∘ₗ (e k β hβ).symm else 0
  refine ⟨g, fun k β hβ L hL => ?_⟩
  rw [hg L _ ⟨_, _, _, _, _, _, isEndFrame_fibreEnds hκ hβ, hL, rfl⟩]
  simp only [dif_pos hβ, he k β hβ]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

end MixedLemmas.Skein
