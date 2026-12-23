import Canon.Other.Proofs.Lemmas.Manifold.Surface.LevelCopies
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Charts along the seam of two surfaces

Along a seam in the boundary a surface has coordinates in the upper half plane in which the seam is
the first axis with a given parameter. Two such half planes glued along a part of their axes are a
plane, or a half plane at an end of the seam.

## Main results

* `Canon.exists_seamCoord`
* `Canon.exists_seamChart_interior`, `Canon.exists_seamChart_end`
-/

noncomputable section

open Set Filter Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M]

/-- A set is open when it is relatively open in each of two closed sets that cover the space. -/
lemma isOpen_of_isOpen_preimage_closed_cover {X₁ X₂ A : Set M} (h₁ : IsClosed X₁)
    (h₂ : IsClosed X₂) (hcov : X₁ ∪ X₂ = univ) (hA₁ : IsOpen (Subtype.val ⁻¹' A : Set X₁))
    (hA₂ : IsOpen (Subtype.val ⁻¹' A : Set X₂)) : IsOpen A := by
  rw [← isClosed_compl_iff]
  have e : Aᶜ = Subtype.val '' (Subtype.val ⁻¹' A : Set X₁)ᶜ ∪
      Subtype.val '' (Subtype.val ⁻¹' A : Set X₂)ᶜ := by
    ext y
    refine ⟨fun hy => ?_, ?_⟩
    · rcases eq_univ_iff_forall.1 hcov y with h | h
      exacts [Or.inl ⟨⟨y, h⟩, hy, rfl⟩, Or.inr ⟨⟨y, h⟩, hy, rfl⟩]
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) <;> exact hz
  rw [e]
  exact (h₁.isClosedEmbedding_subtypeVal.isClosedMap _ hA₁.isClosed_compl).union
    (h₂.isClosedEmbedding_subtypeVal.isClosedMap _ hA₂.isClosed_compl)

/-! ### The model of a seam -/

/-- A point of the closed upper half plane as a point of the half-space. -/
def seamPoint (p : ℝ × ℝ) : EuclideanHalfSpace 2 :=
  ⟨!₂[max p.2 0, p.1], by simp⟩

/-- The map to the half-space is continuous. -/
lemma continuous_seamPoint : Continuous seamPoint := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i <;> simp <;> fun_prop

/-- A point of the half-space as a point of the plane. -/
def seamCoord (y : EuclideanHalfSpace 2) : ℝ × ℝ := (y.1 1, y.1 0)

/-- The coordinates in the plane are continuous. -/
lemma continuous_seamCoord : Continuous seamCoord :=
  ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).prodMk
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)

/-- The coordinates of a point give it back. -/
lemma seamPoint_coord (y : EuclideanHalfSpace 2) : seamPoint (seamCoord y) = y := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [seamPoint, seamCoord, max_eq_left y.2]

/-- A point of the upper half plane is given back by its coordinates. -/
lemma seamCoord_point {p : ℝ × ℝ} (hp : 0 ≤ p.2) : seamCoord (seamPoint p) = p := by
  simp [seamPoint, seamCoord, max_eq_left hp]

/-- A continuous injection of an interval extends to a homeomorphism of the line. -/
lemma exists_homeomorph_eqOn {γ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b)) :
    ∃ Γ : ℝ ≃ₜ ℝ, EqOn Γ γ (Icc a b) := by
  obtain ⟨σ, hσ, hmono⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ StrictMonoOn (fun t => σ * γ t) (Icc a b) := by
    rcases hc.strictMonoOn_of_injOn_Icc' hab hi with h | h
    · exact ⟨1, one_mul 1, by simpa using h⟩
    · exact ⟨-1, by norm_num, fun s hs t ht hst => by simpa using h hs ht hst⟩
  let cl : ℝ → ℝ := fun t => max a (min b t)
  have hcl : ∀ t, cl t ∈ Icc a b := fun t => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  let G : ℝ → ℝ := fun t => σ * γ (cl t) + (t - cl t)
  have hGc : Continuous G :=
    (continuous_const.mul (hc.comp_continuous (by fun_prop) hcl)).add (by fun_prop)
  have hclm : Monotone cl := fun s t h => max_le_max le_rfl (min_le_min le_rfl h)
  have hle : ∀ s t, s ≤ t → s - cl s ≤ t - cl t := fun s t h => by
    simp only [cl]
    rcases max_cases a (min b s) with ⟨e, he⟩ | ⟨e, he⟩ <;>
      rcases max_cases a (min b t) with ⟨e', he'⟩ | ⟨e', he'⟩ <;> rw [e, e'] <;>
      rcases min_cases b s with ⟨f, hf⟩ | ⟨f, hf⟩ <;>
      rcases min_cases b t with ⟨f', hf'⟩ | ⟨f', hf'⟩ <;> linarith
  have hG : StrictMono G := fun s t hst => by
    simp only [G]
    rcases (hclm hst.le).eq_or_lt with e | e
    · rw [e]; linarith
    · have : σ * γ (cl s) < σ * γ (cl t) := hmono (hcl s) (hcl t) e
      linarith [hle s t hst.le]
  have htop : Tendsto G atTop atTop := by
    refine tendsto_atTop_mono' atTop (f₁ := fun t => σ * γ b + (t - b)) ?_
      (tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_right _ (-b) tendsto_id))
    filter_upwards [eventually_ge_atTop b] with t ht
    simp [G, cl, min_eq_left ht, max_eq_right hab]
  have hbot : Tendsto G atBot atBot := by
    refine tendsto_atBot_mono' atBot (f₁ := fun t => σ * γ a + (t - a)) ?_
      (tendsto_atBot_add_const_left _ _ (tendsto_atBot_add_const_right _ (-a) tendsto_id))
    filter_upwards [eventually_le_atBot a] with t ht
    simp [G, cl, min_eq_right (ht.trans hab), max_eq_left ht]
  let e : ℝ ≃ₜ ℝ :=
    (hG.orderIsoOfSurjective G (hGc.surjective htop hbot)).toHomeomorph
  refine ⟨e.trans (Homeomorph.mulLeft₀ σ fun h => by simp [h] at hσ), fun t ht => ?_⟩
  show σ * G t = γ t
  simp [G, cl, min_eq_right ht.2, max_eq_right ht.1, ← mul_assoc, hσ]

/-! ### One side of a seam -/

/-- The closed box of half width and height `δ` over the seam. -/
def seamBox (δ : ℝ) : Set (ℝ × ℝ) := Icc (-δ) δ ×ˢ Icc 0 δ

/-- The box without its sides and top. -/
def openSeamBox (δ : ℝ) : Set (ℝ × ℝ) := Ioo (-δ) δ ×ˢ Ico 0 δ

/-- Near a point of a seam a surface has coordinates in which the seam runs along the first axis
with a given parameter, from the left end or from a level `l` on. -/
theorem exists_seamCoord {F J : Set M} (hF : IsTopologicalManifoldWithBoundary 2 F) (hJF : J ⊆ F)
    (hJb : ∀ y : F, (y : M) ∈ J → y ∈ manifoldBoundary 2 F) {j : ℝ → M} {l η : ℝ} (hη : 0 < η)
    (hl : l ≤ 0) (hjc : ContinuousOn j (Icc l η)) (hji : InjOn j (Icc l η))
    (hjJ : MapsTo j (Icc l η) J) (hjo : j '' Icc l η ∈ 𝓝[J] (j 0)) :
    ∃ k : ℝ × ℝ → M, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ContinuousOn k (seamBox δ) ∧ InjOn k (seamBox δ) ∧ MapsTo k (seamBox δ) F ∧
      IsOpen (Subtype.val ⁻¹' (k '' openSeamBox δ) : Set F) ∧
      (∀ p ∈ seamBox δ, k p ∈ J → p.2 = 0 ∧ l ≤ p.1) ∧
      ∀ t ∈ Icc (-δ) δ, l ≤ t → k (t, 0) = j t := by
  classical
  have h0 : (0 : ℝ) ∈ Icc l η := ⟨hl, hη.le⟩
  obtain ⟨e, hex, he0⟩ := hF.mem_manifoldBoundary_iff.1
    (hJb ⟨j 0, hJF (hjJ h0)⟩ (hjJ h0))
  set x₀ : F := ⟨j 0, hJF (hjJ h0)⟩
  -- the seam read in the chart
  let J' : ℝ → F := fun t => if h : j t ∈ F then ⟨j t, h⟩ else x₀
  have hJ' : ∀ t ∈ Icc l η, (J' t : M) = j t := fun t ht => by
    simp [J', hJF (hjJ ht)]
  have hJc : ContinuousOn J' (Icc l η) :=
    (Topology.IsInducing.subtypeVal.continuousOn_iff (f := J')).2 (hjc.congr hJ')
  have hJ0 : J' 0 = x₀ := Subtype.ext (hJ' 0 h0)
  obtain ⟨η₁, hη₁, hη₁η, hsrc⟩ : ∃ η₁, 0 < η₁ ∧ η₁ ≤ η ∧
      ∀ t ∈ Icc l η, |t| ≤ η₁ → J' t ∈ e.source := by
    have : J' ⁻¹' e.source ∈ 𝓝[Icc l η] 0 :=
      hJc 0 h0 (e.open_source.mem_nhds (by rwa [hJ0]))
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 this
    exact ⟨min (ε / 2) η, lt_min (half_pos hε) hη, min_le_right _ _, fun t ht htη => hεs
      ⟨by simpa using lt_of_le_of_lt (htη.trans (min_le_left _ _)) (half_lt_self hε), ht⟩⟩
  set a := max l (-η₁)
  have ha : a ≤ 0 := max_le hl (by linarith)
  have hI : ∀ t ∈ Icc a η₁, t ∈ Icc l η ∧ |t| ≤ η₁ := fun t ht =>
    ⟨⟨(le_max_left _ _).trans ht.1, ht.2.trans hη₁η⟩,
      abs_le.2 ⟨(le_max_right _ _).trans ht.1, ht.2⟩⟩
  let γ : ℝ → ℝ := fun t => (seamCoord (e (J' t))).1
  have hline : ∀ t ∈ Icc a η₁, seamCoord (e (J' t)) = (γ t, 0) := fun t ht => by
    refine Prod.ext rfl (mem_manifoldBoundary_halfSpace_iff.1 ?_)
    exact (OpenPartialHomeomorph.mem_manifoldBoundary_iff e (hsrc t (hI t ht).1 (hI t ht).2)).1
      (hJb _ (by rw [hJ' t (hI t ht).1]; exact hjJ (hI t ht).1))
  have hγc : ContinuousOn γ (Icc a η₁) :=
    (continuous_seamCoord.fst).comp_continuousOn
      (e.continuousOn.comp (hJc.mono fun t ht => (hI t ht).1)
        fun t ht => hsrc t (hI t ht).1 (hI t ht).2)
  have hγi : InjOn γ (Icc a η₁) := fun s hs t ht h => by
    refine hji (hI s hs).1 (hI t ht).1 ?_
    have h' : e (J' s) = e (J' t) := by
      rw [← seamPoint_coord (e (J' s)), hline s hs, h, ← hline t ht, seamPoint_coord]
    rw [← hJ' s (hI s hs).1, ← hJ' t (hI t ht).1,
      e.injOn (hsrc s (hI s hs).1 (hI s hs).2) (hsrc t (hI t ht).1 (hI t ht).2) h']
  obtain ⟨Γ, hΓ⟩ := exists_homeomorph_eqOn (ha.trans hη₁.le) hγc hγi
  have hΓ0 : seamPoint (Γ 0, 0) = e x₀ := by
    rw [hΓ ⟨ha, hη₁.le⟩, ← hline 0 ⟨ha, hη₁.le⟩, seamPoint_coord, hJ0]
  let q : ℝ × ℝ → EuclideanHalfSpace 2 := fun p => seamPoint (Γ p.1, p.2)
  have hq : Continuous q := continuous_seamPoint.comp (by fun_prop)
  let k : ℝ × ℝ → M := fun p => (e.symm (q p) : M)
  have hk0 : k (0, 0) = j 0 := by
    show ((e.symm (seamPoint (Γ 0, 0)) : F) : M) = j 0
    rw [hΓ0, e.left_inv hex]
  -- the seam near the point is inside the parameter range
  obtain ⟨W, hW, hW0, hWJ⟩ : ∃ W : Set M, IsOpen W ∧ j 0 ∈ W ∧
      ∀ y ∈ W ∩ J, ∃ t ∈ Icc a η₁, j t = y := by
    obtain ⟨N, hN, hNJ⟩ : ∃ N ∈ 𝓝[J] (j 0), ∀ y ∈ N, ∃ t ∈ Icc l η, j t = y :=
      ⟨_, hjo, fun y hy => hy⟩
    have hc := ((hjc.mono (show Icc l η ∩ {t | η₁ ≤ |t|} ⊆ Icc l η from inter_subset_left))
      |> fun h => (isCompact_Icc.inter_right (isClosed_le continuous_const
        continuous_abs)).image_of_continuousOn h)
    have := hF.t2Space
    have hnot : x₀ ∉ (Subtype.val ⁻¹' (j '' (Icc l η ∩ {t | η₁ ≤ |t|})) : Set F) := by
      rintro ⟨t, ⟨ht, htη⟩, he⟩
      obtain rfl : t = 0 := hji ht h0 he
      simp only [mem_ofPred_eq, abs_zero] at htη
      linarith
    have hcl : IsClosed (Subtype.val ⁻¹' (j '' (Icc l η ∩ {t | η₁ ≤ |t|})) : Set F) := by
      refine (Topology.IsEmbedding.subtypeVal.isCompact_preimage_iff ?_).2 hc |>.isClosed
      rintro _ ⟨t, ⟨ht, -⟩, rfl⟩
      exact ⟨⟨j t, hJF (hjJ ht)⟩, rfl⟩
    obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.1 hcl.isOpen_compl
    have hV0 : j 0 ∈ V := show x₀ ∈ Subtype.val ⁻¹' V by rw [hVe]; exact hnot
    obtain ⟨O, hO, hO0, hOJ⟩ := mem_nhdsWithin.1 hN
    refine ⟨O ∩ V, hO.inter hV, ⟨hO0, hV0⟩, fun y ⟨⟨hyO, hyV⟩, hyJ⟩ => ?_⟩
    obtain ⟨t, ht, rfl⟩ := hNJ y (hOJ ⟨hyO, hyJ⟩)
    refine ⟨t, ⟨max_le ht.1 ?_, ?_⟩, rfl⟩ <;>
    · have : ¬ η₁ ≤ |t| := fun hle => by
        have : (⟨j t, hJF hyJ⟩ : F) ∈ Subtype.val ⁻¹' V := hyV
        rw [hVe] at this
        exact this ⟨t, ⟨ht, hle⟩, rfl⟩
      linarith [(abs_lt.1 (not_le.1 this)).1, (abs_lt.1 (not_le.1 this)).2]
  have hgood : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ η₁ ∧
      ∀ p ∈ seamBox δ, q p ∈ e.target ∧ k p ∈ W := by
    have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), q p ∈ e.target ∧ k p ∈ W := by
      have ht : q (0, 0) ∈ e.target := by
        show seamPoint (Γ 0, 0) ∈ e.target
        rw [hΓ0]; exact e.map_source hex
      have hk : ContinuousAt k (0, 0) :=
        continuous_subtype_val.continuousAt.comp ((e.continuousAt_symm ht).comp hq.continuousAt)
      exact (hq.continuousAt.eventually (e.open_target.mem_nhds ht)).and
        (hk.eventually (hW.mem_nhds (by rwa [hk0])))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε hη₁)] with δ hδ
    refine ⟨(hδ.2.trans_le (min_le_right _ _)).le, fun p hp => hball ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    have := hδ.2.trans_le (min_le_left ε η₁)
    simp only [sub_zero, abs_lt]
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hlu : ∀ p : ℝ × ℝ, 0 ≤ p.2 → seamCoord (q p) = (Γ p.1, p.2) := fun p hp =>
    seamCoord_point (p := (Γ p.1, p.2)) hp
  refine ⟨k, ?_⟩
  filter_upwards [hgood, eventually_mem_nhdsWithin] with δ ⟨hδη, hδ⟩ (hδ0 : 0 < δ)
  refine ⟨continuous_subtype_val.comp_continuousOn
      (e.continuousOn_symm.comp hq.continuousOn fun p hp => (hδ p hp).1), fun p hp p' hp' h => ?_,
    fun p _ => (e.symm (q p)).2, ?_, fun p hp hpJ => ?_, fun t ht hlt => ?_⟩
  · have := congrArg seamCoord (e.symm.injOn (hδ p hp).1 (hδ p' hp').1 (Subtype.ext h))
    rw [hlu p hp.2.1, hlu p' hp'.2.1, Prod.mk.injEq] at this
    exact Prod.ext (Γ.injective this.1) this.2
  · have hsub : openSeamBox δ ⊆ seamBox δ :=
      prod_mono Ioo_subset_Icc_self Ico_subset_Icc_self
    have e1 : (Subtype.val ⁻¹' (k '' openSeamBox δ) : Set F) = e.symm '' (q '' openSeamBox δ) := by
      ext y
      refine ⟨fun ⟨p, hp, h⟩ => ⟨q p, ⟨p, hp, rfl⟩, Subtype.ext h⟩, ?_⟩
      rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, rfl⟩
    rw [e1]
    refine e.symm.isOpen_image_of_subset_source ?_ fun y ⟨p, hp, hpy⟩ => hpy ▸ (hδ p (hsub hp)).1
    have e2 : q '' openSeamBox δ =
        seamCoord ⁻¹' ((fun z : ℝ × ℝ => (Γ.symm z.1, z.2)) ⁻¹' (Ioo (-δ) δ ×ˢ Iio δ)) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        simp only [mem_preimage, hlu p hp.2.1, Homeomorph.symm_apply_apply]
        exact ⟨hp.1, hp.2.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨_, ⟨h1, y.2, h2⟩, by simp [q, seamPoint_coord]⟩
    rw [e2]
    exact ((isOpen_Ioo.prod isOpen_Iio).preimage (by fun_prop)).preimage continuous_seamCoord
  · obtain ⟨t, ht, htp⟩ := hWJ _ ⟨(hδ p hp).2, hpJ⟩
    have : J' t = e.symm (q p) := Subtype.ext ((hJ' t (hI t ht).1).trans htp)
    have h' := congrArg (fun z => seamCoord (e z)) this
    simp only [hline t ht, e.right_inv (hδ p hp).1, hlu p hp.2.1,
      Prod.mk.injEq, ← hΓ ht, Γ.injective.eq_iff] at h'
    exact ⟨h'.2.symm, h'.1 ▸ (hI t ht).1.1⟩
  · have ht' : t ∈ Icc a η₁ := ⟨max_le hlt (by linarith [ht.1]), ht.2.trans hδη⟩
    show ((e.symm (seamPoint (Γ t, 0)) : F) : M) = j t
    rw [hΓ ht', ← hline t ht', seamPoint_coord, e.left_inv (hsrc t (hI t ht').1 (hI t ht').2),
      hJ' t (hI t ht').1]

/-- What is asked of the coordinates of one side of a seam at size `δ`. -/
def IsSeamCoord (F J : Set M) (j : ℝ → M) (l δ : ℝ) (k : ℝ × ℝ → M) : Prop :=
  ContinuousOn k (seamBox δ) ∧ InjOn k (seamBox δ) ∧ MapsTo k (seamBox δ) F ∧
    IsOpen (Subtype.val ⁻¹' (k '' openSeamBox δ) : Set F) ∧
    (∀ p ∈ seamBox δ, k p ∈ J → p.2 = 0 ∧ l ≤ p.1) ∧
    ∀ t ∈ Icc (-δ) δ, l ≤ t → k (t, 0) = j t

/-! ### The two sides together -/

/-- A model of two half planes glued along a part of their edges, read by a fold `P` in the upper
half plane, gives a chart of two surfaces glued along a seam. -/
theorem exists_seamChart [T2Space M] {F₁ F₂ : Set M} (h₁ : IsClosed F₁) (h₂ : IsClosed F₂)
    {j : ℝ → M} {l δ : ℝ} (hδ : 0 < δ) (hl0 : l ≤ 0) {k₁ k₂ : ℝ × ℝ → M}
    (hk₁ : IsSeamCoord F₁ (F₁ ∩ F₂) j l δ k₁) (hk₂ : IsSeamCoord F₂ (F₁ ∩ F₂) j l δ k₂)
    {N : Type*} [TopologicalSpace N] {π : N → ℝ × ℝ} (hπ : IsClosedEmbedding π) {o : N}
    (ho : π o = (0, 0)) {P : ℝ × ℝ → ℝ × ℝ} (hP : Continuous P)
    (hPnn : ∀ n, 0 ≤ (P (π n)).2) (hP0 : P (0, 0) = (0, 0))
    (hPb : ∀ n, P (π n) ∈ seamBox δ → ((π n).2 = 0 ↔ (P (π n)).2 = 0 ∧ l ≤ (P (π n)).1))
    (hPinj : ∀ n n', 0 ≤ (π n).2 * (π n').2 → P (π n) = P (π n') → π n = π n')
    (hPup : ∀ p : ℝ × ℝ, 0 ≤ p.2 → ∃ n, P (π n) = p ∧ 0 ≤ (π n).2)
    (hPdown : ∀ p : ℝ × ℝ, 0 ≤ p.2 → ∃ n, P (π n) = p ∧ (π n).2 ≤ 0)
    (hbdd : Bornology.IsBounded {q ∈ range π | P q ∈ seamBox δ}) :
    ∃ e : OpenPartialHomeomorph ↥(F₁ ∪ F₂) N, ∃ hx : j 0 ∈ F₁ ∪ F₂,
      ⟨j 0, hx⟩ ∈ e.source ∧ e ⟨j 0, hx⟩ = o := by
  classical
  obtain ⟨hc₁, hi₁, hm₁, ho₁, hJ₁, hj₁⟩ := hk₁
  obtain ⟨hc₂, hi₂, hm₂, ho₂, hJ₂, hj₂⟩ := hk₂
  set K : Set (ℝ × ℝ) := {q ∈ range π | P q ∈ seamBox δ} with hKdef
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded
    (hπ.isClosed_range.inter ((isClosed_Icc.prod isClosed_Icc).preimage hP)) hbdd
  let g : ℝ × ℝ → M := fun q => if 0 ≤ q.2 then k₁ (P q) else k₂ (P q)
  have hg₀ : ∀ q ∈ K, q.2 = 0 → k₁ (P q) = k₂ (P q) := fun q hq h => by
    obtain ⟨⟨n, rfl⟩, hq⟩ := hq
    obtain ⟨h2, hl⟩ := (hPb n hq).1 h
    rw [show P (π n) = ((P (π n)).1, 0) from Prod.ext rfl h2, hj₁ _ hq.1 hl, hj₂ _ hq.1 hl]
  have hg₁ : ∀ q ∈ K, 0 ≤ q.2 → g q = k₁ (P q) := fun q _ h => if_pos h
  have hg₂ : ∀ q ∈ K, q.2 ≤ 0 → g q = k₂ (P q) := fun q hq h => by
    by_cases h' : 0 ≤ q.2
    · rw [hg₁ q hq h', hg₀ q hq (le_antisymm h h')]
    · exact if_neg h'
  have hgc : ContinuousOn g K := by
    have hKc := hK.isClosed
    rw [show K = (K ∩ {q | 0 ≤ q.2}) ∪ (K ∩ {q | q.2 ≤ 0}) by
      rw [← inter_union_distrib_left]; exact (inter_eq_left.2 fun q _ => le_total 0 q.2).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (hKc.inter (isClosed_le continuous_const continuous_snd))
      (hKc.inter (isClosed_le continuous_snd continuous_const))
    · exact (hc₁.comp hP.continuousOn fun q hq => hq.1.2).congr fun q hq => hg₁ q hq.1 hq.2
    · exact (hc₂.comp hP.continuousOn fun q hq => hq.1.2).congr fun q hq => hg₂ q hq.1 hq.2
  -- a point of both surfaces sits on the axis
  have hax₁ : ∀ q ∈ K, k₁ (P q) ∈ F₂ → q.2 = 0 := fun q hq h => by
    obtain ⟨⟨n, rfl⟩, hq⟩ := hq
    exact (hPb n hq).2 (hJ₁ _ hq ⟨hm₁ hq, h⟩)
  have hax₂ : ∀ q ∈ K, k₂ (P q) ∈ F₁ → q.2 = 0 := fun q hq h => by
    obtain ⟨⟨n, rfl⟩, hq⟩ := hq
    exact (hPb n hq).2 (hJ₂ _ hq ⟨h, hm₂ hq⟩)
  have hgi : InjOn g K := by
    have same₁ : ∀ q ∈ K, ∀ q' ∈ K, 0 ≤ q.2 → 0 ≤ q'.2 → g q = g q' → q = q' := by
      intro q hq q' hq' h h' e
      rw [hg₁ q hq h, hg₁ q' hq' h'] at e
      obtain ⟨⟨n, rfl⟩, hb⟩ := hq
      obtain ⟨⟨n', rfl⟩, hb'⟩ := hq'
      exact hPinj n n' (mul_nonneg h h') (hi₁ hb hb' e)
    have mixed : ∀ q ∈ K, ∀ q' ∈ K, 0 ≤ q.2 → q'.2 ≤ 0 → g q = g q' → q = q' := by
      intro q hq q' hq' h h' e
      rw [hg₁ q hq h, hg₂ q' hq' h'] at e
      have h'' := hax₂ q' hq' (e ▸ hm₁ hq.2)
      exact same₁ q hq q' hq' h h''.ge (by
        rw [hg₁ q hq h, hg₂ q' hq' h', e])
    intro q hq q' hq' e
    rcases le_total 0 q.2 with h | h <;> rcases le_total 0 q'.2 with h' | h'
    · exact same₁ q hq q' hq' h h' e
    · exact mixed q hq q' hq' h h' e
    · exact (mixed q' hq' q hq h' h e.symm).symm
    · rw [hg₂ q hq h, hg₂ q' hq' h'] at e
      obtain ⟨⟨n, rfl⟩, hb⟩ := hq
      obtain ⟨⟨n', rfl⟩, hb'⟩ := hq'
      exact hPinj n n' (mul_nonneg_of_nonpos_of_nonpos h h') (hi₂ hb hb' e)
  have hgF : ∀ q ∈ K, g q ∈ F₁ ∪ F₂ := fun q hq => by
    by_cases h : 0 ≤ q.2
    · exact Or.inl (by rw [hg₁ q hq h]; exact hm₁ hq.2)
    · exact Or.inr (by rw [hg₂ q hq (not_le.1 h).le]; exact hm₂ hq.2)
  -- the open part of the model
  set V : Set N := (fun n => P (π n)) ⁻¹' (Ioo (-δ) δ ×ˢ Iio δ)
  have hV : IsOpen V := (isOpen_Ioo.prod isOpen_Iio).preimage (hP.comp hπ.continuous)
  have hVK : ∀ n ∈ V, π n ∈ K := fun n hn =>
    ⟨mem_range_self n, ⟨hn.1.1.le, hn.1.2.le⟩, hPnn n, hn.2.le⟩
  have hVo : ∀ n ∈ V, P (π n) ∈ openSeamBox δ := fun n hn => ⟨hn.1, hPnn n, hn.2⟩
  have hoV : o ∈ V := by
    show P (π o) ∈ Ioo (-δ) δ ×ˢ Iio δ
    rw [ho, hP0]
    exact ⟨⟨by linarith, hδ⟩, hδ⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let G : K → ↥(F₁ ∪ F₂) := fun q => ⟨g q, hgF q q.2⟩
  have hG : IsEmbedding G :=
    ((hgc.domRestrict.subtype_mk _).isClosedEmbedding fun q q' h =>
      Subtype.ext (hgi q.2 q'.2 (congrArg Subtype.val h))).isEmbedding
  let H : V → ↥(F₁ ∪ F₂) := fun n => G ⟨π n, hVK n n.2⟩
  have hH : IsEmbedding H := hG.comp (IsEmbedding.codRestrict
    (hπ.isEmbedding.comp (IsEmbedding.subtypeVal (p := (· ∈ V)))) K fun n => hVK n.1 n.2)
  have hHr : IsOpen (range H) := by
    refine isOpen_of_isOpen_preimage_closed_cover (h₁.preimage continuous_subtype_val)
      (h₂.preimage continuous_subtype_val) (eq_univ_of_forall fun y => y.2) ?_ ?_
    · have e : (Subtype.val ⁻¹' range H : Set (Subtype.val ⁻¹' F₁ : Set ↥(F₁ ∪ F₂))) =
          (fun z => (⟨z.1.1, z.2⟩ : F₁)) ⁻¹' (Subtype.val ⁻¹' (k₁ '' openSeamBox δ)) := by
        ext z
        constructor
        · rintro ⟨n, hn⟩
          have hn' : g (π n) = z.1.1 := congrArg Subtype.val hn
          refine ⟨P (π n), hVo n n.2, ?_⟩
          by_cases h : 0 ≤ (π n).2
          · rwa [hg₁ _ (hVK n n.2) h] at hn'
          · rw [hg₂ _ (hVK n n.2) (not_le.1 h).le] at hn'
            exact absurd (hax₂ _ (hVK n n.2) (hn' ▸ z.2)).ge h
        · rintro ⟨p, hp, hpz⟩
          obtain ⟨n, rfl, hn⟩ := hPup p hp.2.1
          have hnV : n ∈ V := ⟨hp.1, hp.2.2⟩
          exact ⟨⟨n, hnV⟩, Subtype.ext ((hg₁ _ (hVK n hnV) hn).trans hpz)⟩
      rw [e]
      exact ho₁.preimage (by fun_prop)
    · have e : (Subtype.val ⁻¹' range H : Set (Subtype.val ⁻¹' F₂ : Set ↥(F₁ ∪ F₂))) =
          (fun z => (⟨z.1.1, z.2⟩ : F₂)) ⁻¹' (Subtype.val ⁻¹' (k₂ '' openSeamBox δ)) := by
        ext z
        constructor
        · rintro ⟨n, hn⟩
          have hn' : g (π n) = z.1.1 := congrArg Subtype.val hn
          refine ⟨P (π n), hVo n n.2, ?_⟩
          by_cases h : (π n).2 ≤ 0
          · rwa [hg₂ _ (hVK n n.2) h] at hn'
          · rw [hg₁ _ (hVK n n.2) (not_le.1 h).le] at hn'
            exact absurd (hax₁ _ (hVK n n.2) (hn' ▸ z.2)).le h
        · rintro ⟨p, hp, hpz⟩
          obtain ⟨n, rfl, hn⟩ := hPdown p hp.2.1
          have hnV : n ∈ V := ⟨hp.1, hp.2.2⟩
          exact ⟨⟨n, hnV⟩, Subtype.ext ((hg₂ _ (hVK n hnV) hn).trans hpz)⟩
      rw [e]
      exact ho₂.preimage (by fun_prop)
  have hg0 : g (π o) = j 0 := by
    rw [hg₁ _ (hVK o hoV) (by rw [ho]), ho, hP0, hj₁ 0 ⟨by linarith, hδ.le⟩ hl0]
  have : Nonempty V := ⟨⟨o, hoV⟩⟩
  set E := (IsOpenEmbedding.toOpenPartialHomeomorph H ⟨hH, hHr⟩).symm
  have : Nonempty ↥(⟨V, hV⟩ : TopologicalSpace.Opens N) := ⟨⟨o, hoV⟩⟩
  refine ⟨E.trans ((⟨V, hV⟩ : TopologicalSpace.Opens N).openPartialHomeomorphSubtypeCoe this),
    hg0 ▸ hgF _ (hVK o hoV), ?_⟩
  have hEo : E ⟨j 0, hg0 ▸ hgF _ (hVK o hoV)⟩ = ⟨o, hoV⟩ := by
    rw [show (⟨j 0, _⟩ : ↥(F₁ ∪ F₂)) = H ⟨o, hoV⟩ from Subtype.ext hg0.symm]
    exact IsOpenEmbedding.toOpenPartialHomeomorph_left_inv H ⟨hH, hHr⟩
  refine ⟨⟨⟨⟨o, hoV⟩, trivial, Subtype.ext hg0⟩, trivial⟩, ?_⟩
  show ((E ⟨j 0, _⟩ : V) : N) = o
  rw [hEo]

/-- A folded half plane as a model of a seam that ends. -/
def seamFold (q : ℝ × ℝ) : ℝ × ℝ := (q.1 - |q.2|, min q.1 |q.2|)

/-- The fold is continuous. -/
lemma continuous_seamFold : Continuous seamFold := by unfold seamFold; fun_prop

/-- The plane as Euclidean space. -/
def seamPlane : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ where
  toFun v := (v 0, v 1)
  invFun p := !₂[p.1, p.2]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv p := rfl
  continuous_toFun := (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)

/-- The closed right half plane of the second half-space. -/
def seamRightCoord (y : EuclideanHalfSpace 2) : ℝ × ℝ := (y.1 0, y.1 1)

/-- The right half plane is closed in the plane. -/
lemma isClosedEmbedding_seamRightCoord : IsClosedEmbedding seamRightCoord :=
  seamPlane.isClosedEmbedding.comp (isClosed_Ici.preimage
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).isClosedEmbedding_subtypeVal

/-- Two surfaces glued along a seam have a plane chart at a point where the seam goes on. -/
theorem exists_seamChart_interior [T2Space M] {F₁ F₂ : Set M} (h₁ : IsClosed F₁)
    (h₂ : IsClosed F₂) {j : ℝ → M} {l δ : ℝ} (hδ : 0 < δ) (hl : l ≤ -δ) {k₁ k₂ : ℝ × ℝ → M}
    (hk₁ : IsSeamCoord F₁ (F₁ ∩ F₂) j l δ k₁) (hk₂ : IsSeamCoord F₂ (F₁ ∩ F₂) j l δ k₂) :
    ∃ hx : j 0 ∈ F₁ ∪ F₂, ⟨j 0, hx⟩ ∈ manifoldInterior 2 ↥(F₁ ∪ F₂) := by
  obtain ⟨e, hx, hes, -⟩ := exists_seamChart h₁ h₂ hδ (by linarith) hk₁ hk₂
    (π := seamPlane) seamPlane.isClosedEmbedding
    (o := seamPlane.symm (0, 0)) (seamPlane.apply_symm_apply _)
    (P := fun q => (q.1, |q.2|)) (by fun_prop) (fun n => abs_nonneg _) (by simp)
    (fun n hn => ⟨fun h => ⟨by simp [h], hl.trans hn.1.1⟩, fun h => abs_eq_zero.1 h.1⟩)
    (fun n n' hs h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      refine Prod.ext h1 ?_
      rcases abs_eq_abs.1 h2 with h3 | h3
      · exact h3
      · rw [h3] at hs ⊢
        rw [show (seamPlane n').2 = 0 by nlinarith, neg_zero])
    (fun p hp => ⟨seamPlane.symm p, by simp [abs_of_nonneg hp], by simpa using hp⟩)
    (fun p hp => ⟨seamPlane.symm (p.1, -p.2), by simp [abs_of_nonneg hp], by simpa using hp⟩)
    ((Metric.isBounded_Icc (-δ) δ).prod (Metric.isBounded_Icc (-δ) δ) |>.subset
      fun q hq => ⟨hq.2.1, abs_le.1 hq.2.2.2⟩)
  exact ⟨hx, e, hes⟩

/-- Two surfaces glued along a seam have a half-space chart at an end of the seam, which is a
boundary point. -/
theorem exists_seamChart_end [T2Space M] {F₁ F₂ : Set M} (h₁ : IsClosed F₁)
    (h₂ : IsClosed F₂) {j : ℝ → M} {δ : ℝ} (hδ : 0 < δ) {k₁ k₂ : ℝ × ℝ → M}
    (hk₁ : IsSeamCoord F₁ (F₁ ∩ F₂) j 0 δ k₁) (hk₂ : IsSeamCoord F₂ (F₁ ∩ F₂) j 0 δ k₂) :
    ∃ hx : j 0 ∈ F₁ ∪ F₂, ∃ e : OpenPartialHomeomorph ↥(F₁ ∪ F₂) (EuclideanHalfSpace 2),
      ⟨j 0, hx⟩ ∈ e.source ∧ (e ⟨j 0, hx⟩).1 0 = 0 := by
  have hor : seamRightCoord ⟨!₂[0, 0], by simp⟩ = (0, 0) := by simp [seamRightCoord]
  have hinv : ∀ p : ℝ × ℝ, 0 ≤ p.2 →
      seamFold (max p.1 0 + p.2, max (-p.1) 0 + p.2) = p ∧
        seamFold (max p.1 0 + p.2, -(max (-p.1) 0 + p.2)) = p := fun p hp => by
    have h0 : 0 ≤ max (-p.1) 0 + p.2 := by positivity
    simp only [seamFold, abs_neg, abs_of_nonneg h0, and_self]
    rcases le_total 0 p.1 with h | h <;> simp [h]
  obtain ⟨e, hx, hes, he⟩ := exists_seamChart h₁ h₂ hδ le_rfl hk₁ hk₂
    (π := seamRightCoord) isClosedEmbedding_seamRightCoord
    (o := ⟨!₂[0, 0], by simp⟩) hor
    (P := seamFold) continuous_seamFold (fun n => le_min n.2 (abs_nonneg _))
    (by simp [seamFold])
    (fun n _ => by
      have h0 : 0 ≤ (seamRightCoord n).1 := n.2
      simp only [seamFold]
      refine ⟨fun h => by simp [h, h0], fun ⟨h1, h2⟩ => abs_eq_zero.1 ?_⟩
      rcases min_choice (seamRightCoord n).1 |(seamRightCoord n).2| with e | e <;> rw [e] at h1
      · linarith [abs_nonneg (seamRightCoord n).2]
      · exact h1)
    (fun n n' hs h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      simp only [seamFold] at h1 h2
      have ha : |(seamRightCoord n).2| = |(seamRightCoord n').2| := by
        rcases min_cases (seamRightCoord n).1 |(seamRightCoord n).2| with ⟨e, f⟩ | ⟨e, f⟩ <;>
          rcases min_cases (seamRightCoord n').1 |(seamRightCoord n').2| with
            ⟨e', f'⟩ | ⟨e', f'⟩ <;>
          linarith
      refine Prod.ext (by linarith) ?_
      rcases abs_eq_abs.1 ha with h3 | h3
      · exact h3
      · rw [h3] at hs ⊢
        rw [show (seamRightCoord n').2 = 0 by nlinarith, neg_zero])
    (fun p hp => ⟨⟨!₂[max p.1 0 + p.2, max (-p.1) 0 + p.2], by simp; positivity⟩,
      (hinv p hp).1, by simp [seamRightCoord]; positivity⟩)
    (fun p hp => ⟨⟨!₂[max p.1 0 + p.2, -(max (-p.1) 0 + p.2)], by simp; positivity⟩,
      (hinv p hp).2, by simp only [seamRightCoord, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; linarith [le_max_right (-p.1) 0]⟩)
    ((Metric.isBounded_Icc (-(2 * δ)) (2 * δ)).prod (Metric.isBounded_Icc (-(2 * δ)) (2 * δ))
      |>.subset fun q ⟨⟨n, hn⟩, ⟨h1, h2⟩, h3, h4⟩ => by
        have h0 : 0 ≤ q.1 := hn ▸ n.2
        simp only [seamFold] at h1 h2 h4
        obtain ⟨hq1, hq2⟩ := abs_le.1 (le_refl |q.2|)
        rcases min_choice q.1 |q.2| with e | e <;> rw [e] at h4 <;>
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
  exact ⟨hx, e, hes, by rw [he]; simp⟩

end Canon

end
