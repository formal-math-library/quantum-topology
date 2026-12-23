/-
Squeezing a compact manifold with boundary into itself.
-/
import Canon.Lemmas.Manifold.CollarPush
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Squeezing a compact manifold with boundary

A compact manifold with boundary has a smooth height function, zero on the boundary and positive
inside, and smooth embeddings `ψ t` of the manifold into itself, for small `t ≥ 0`, that begin with
the identity and have the part of height at least `t` as image, the boundary going to the level `t`.

## Main results

* `Manifold.exists_boundary_squeeze`: the height function and the embeddings.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- A smooth map of the half line along itself with nonzero speed, times the identity, has injective
differentials. -/
theorem injective_mfderiv_halfLineMk_prod {m : ℕ} {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) P] {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ u, 0 ≤ u → 0 ≤ f u) (hfd : ∀ u, deriv f u ≠ 0) (q : EuclideanHalfSpace 1 × P) :
    Injective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m))
      (fun p : EuclideanHalfSpace 1 × P => (halfLineMk (f (halfLineCoord p.1)), p.2)) q) := by
  set g : EuclideanHalfSpace 1 → EuclideanHalfSpace 1 := fun p => halfLineMk (f (halfLineCoord p))
  have hg : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ g :=
    contMDiff_halfLineMk_comp (hf.contMDiff.comp contMDiff_halfLineCoord) fun p =>
      hf0 _ (halfLineCoord_nonneg p)
  have hgd := (hg.mdifferentiableAt (x := q.1) (by simp)).hasMFDerivAt
  let D : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓡∂ 1) (𝓡∂ 1) g q.1
  have hD : ∀ v, D v 0 = deriv f (halfLineCoord q.1) * v 0 := fun v => by
    have h₁ := (hasMFDerivAt_halfLineCoord (g q.1)).comp q.1 hgd
    have h₂ := ((hf.differentiable (by simp) (halfLineCoord q.1)).hasDerivAt.hasFDerivAt
      ).hasMFDerivAt.comp q.1 (hasMFDerivAt_halfLineCoord q.1)
    have h₃ : halfLineCoord ∘ g = f ∘ halfLineCoord := funext fun p =>
      halfLineCoord_mk_of_nonneg (hf0 _ (halfLineCoord_nonneg p))
    rw [h₃] at h₁
    have h₄ := congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ => L v)
      (hasMFDerivAt_unique h₁ h₂)
    exact h₄.trans (mul_comm _ _)
  have h := ((hgd.comp q (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡 m) q)).prodMk
    (hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡 m) q)).mfderiv
  have h' : ∀ v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m),
      mfderiv ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m))
        (fun p : EuclideanHalfSpace 1 × P => (g p.1, p.2)) q v = (D v.1, v.2) := fun v =>
    congrArg (fun L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) => L v) h
  intro v w hvw
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj ((h' v).symm.trans (hvw.trans (h' w)))
  refine Prod.ext ?_ h₂
  ext i
  rw [Subsingleton.elim i 0]
  exact mul_left_cancel₀ (hfd _) ((hD v.1).symm.trans
    ((congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0) h₁).trans (hD w.1)))

/-- A smooth function `θ` with compact support on the half line such that `1 - θ` is the identity up
to `1 / 4` and larger than `1 / 4` afterwards. -/
theorem exists_heightProfile : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ u, 1 / 2 ≤ u → θ u = 0) ∧
    (∀ u, u ≤ 1 / 4 → 1 - θ u = u) ∧ ∀ u, 1 / 4 < u → 1 / 4 < 1 - θ u := by
  refine ⟨fun u => (1 - Real.smoothTransition (4 * u - 1)) * (1 - u), ?_, fun u hu => ?_,
    fun u hu => ?_, fun u hu => ?_⟩
  · exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))).mul (contDiff_const.sub contDiff_id)
  · simp only [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * u - 1), sub_self,
      zero_mul]
  · simp only [Real.smoothTransition.zero_of_nonpos (by linarith : 4 * u - 1 ≤ 0)]
    ring
  · rcases le_total u (1 / 2) with h | h
    · have h0 := Real.smoothTransition.nonneg (4 * u - 1)
      have h1 := Real.smoothTransition.le_one (4 * u - 1)
      nlinarith
    · simp only [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * u - 1), sub_self,
        zero_mul]
      norm_num

/-- **Squeezing a manifold away from its boundary.**  A compact manifold with boundary has a smooth
height function `H`, positive only at interior points, and maps `ψ t` to itself, continuous in `t`
as well, with `ψ 0` the identity, such that `ψ t` for small `t > 0` is an injective smooth immersion
onto the points of height at least `t`, and exactly the boundary points go to the height `t`. -/
theorem exists_boundary_squeeze {m : ℕ} (X : Type*) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X] :
    ∃ (H : X → ℝ) (ψ : ℝ → X → X) (τ : ℝ), 0 < τ ∧ ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ H ∧
      (∀ x, 0 < H x → (𝓡∂ (m + 1)).IsInteriorPoint x) ∧
      ContinuousOn (fun p : ℝ × X => ψ p.1 p.2) (Icc 0 τ ×ˢ univ) ∧ (∀ x, ψ 0 x = x) ∧
      ∀ t ∈ Ioc 0 τ, ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (ψ t) ∧ Injective (ψ t) ∧
        (∀ x, Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) (ψ t) x)) ∧
        range (ψ t) = {x | t ≤ H x} ∧ ∀ x, H (ψ t x) = t ↔ (𝓡∂ (m + 1)).IsBoundaryPoint x := by
  cases isEmpty_or_nonempty ((𝓡∂ (m + 1)).boundary X) with
  | inl he =>
    have hi : ∀ x : X, (𝓡∂ (m + 1)).IsInteriorPoint x := fun x => by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      exact fun h => he.false ⟨x, h⟩
    refine ⟨fun _ => 1, fun _ => id, 1 / 2, by norm_num, contMDiff_const, fun x _ => hi x,
      continuous_snd.continuousOn, fun _ => rfl, fun t ht => ⟨contMDiff_id, injective_id,
        fun x => ?_, ?_, fun x => ⟨fun h => ?_, fun h => (he.false ⟨x, h⟩).elim⟩⟩⟩
    · rw [mfderiv_id]
      exact injective_id
    · rw [range_id]
      exact (eq_univ_of_forall fun x => ht.2.trans (by norm_num)).symm
    · linarith [ht.2, show (1 : ℝ) = t from h]
  | inr hne =>
  let : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary X) :=
    BoundaryChart.boundaryChartedSpace (m + 1) X
  have : IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary X) :=
    BoundaryChart.isManifold_boundary (m + 1) X
  have : CompactSpace ((𝓡∂ (m + 1)).boundary X) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ (m + 1)) (M := X) (n := ∞) (by simp)).isCompact
  obtain ⟨c, hc, hco, hc0, hcint⟩ := exists_collar_boundary_halfSpace (m := m) (M := X)
  have hci := hco.injective
  obtain ⟨β, hβ, hβn, hβ0, hβz, hβ1, hβm⟩ := exists_halfLinePush
  obtain ⟨θ, hθ, hθz, hθs, hθb⟩ := exists_heightProfile
  -- the height
  have hHc : ∀ q, 1 - collarFun c θ (c q) = 1 - θ (halfLineCoord q.1) := fun q => by
    rw [collarFun_apply hci]
  have hHo : ∀ x ∉ range c, 1 - collarFun c θ x = 1 := fun x hx => by
    rw [collarFun_of_notMem_range hx, sub_zero]
  -- the squeezes
  let f : ℝ → ℝ → ℝ := fun t u => u + β u * (t / β 0)
  have hψc : ∀ t, 0 ≤ t → ∀ q, shift c (collarFun c β) (halfLineMk (t / β 0), c q) =
      c (halfLineMk (f t (halfLineCoord q.1)), q.2) := fun t ht q => by
    rw [shift_collarFun_apply hci, halfLineCoord_mk_of_nonneg (div_nonneg ht hβ0.le)]
  have hψo : ∀ t, ∀ x ∉ range c, shift c (collarFun c β) (halfLineMk (t / β 0), x) = x :=
    fun t x hx => shift_collarFun_of_notMem hci β _ hx
  have hψs := contMDiff_shift_collarFun hc hci hβ hβn hβz
  have hbd : ∀ q, (𝓡∂ (m + 1)).IsBoundaryPoint (c q) ↔ halfLineCoord q.1 = 0 := fun q => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra h0
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hcint q.1 q.2 (lt_of_le_of_ne (halfLineCoord_nonneg _) (Ne.symm h0))) h
    · have : q = (halfLineMk 0, q.2) := Prod.ext (by rw [← h, halfLineMk_coord]) rfl
      rw [this, hc0]
      exact q.2.2
  have hbo : ∀ x ∉ range c, (𝓡∂ (m + 1)).IsInteriorPoint x := fun x hx => by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact fun h => hx ⟨_, hc0 ⟨x, h⟩⟩
  refine ⟨fun x => 1 - collarFun c θ x,
    fun t x => shift c (collarFun c β) (halfLineMk (t / β 0), x), β 0 / 2, half_pos hβ0,
    contMDiff_const.sub (contMDiff_collarFun hc hci hθ hθz), fun x hx => ?_, ?_, fun x => ?_,
    fun t ht => ?_⟩
  · by_cases hr : x ∈ range c
    · obtain ⟨q, rfl⟩ := hr
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, hbd]
      intro h
      exact hx.ne' ((hHc q).trans (by rw [h, hθs 0 (by norm_num)]))
    · exact hbo x hr
  · exact (hψs.continuous.comp ((continuous_halfLineMk.comp
      (continuous_fst.div_const _)).prodMk continuous_snd)).continuousOn
  · by_cases hr : x ∈ range c
    · obtain ⟨q, rfl⟩ := hr
      show shift c (collarFun c β) (halfLineMk (0 / β 0), c q) = c q
      rw [hψc 0 le_rfl]
      show c (halfLineMk (halfLineCoord q.1 + β (halfLineCoord q.1) * (0 / β 0)), q.2) = c q
      rw [zero_div, mul_zero, add_zero, halfLineMk_coord]
    · exact hψo 0 x hr
  have ht0 : 0 ≤ t := ht.1.le
  have hs0 : 0 ≤ t / β 0 := div_nonneg ht0 hβ0.le
  have hs1 : t / β 0 ≤ 1 / 2 := (div_le_iff₀ hβ0).2 (by linarith [ht.2])
  have ht4 : t < 1 / 4 := by linarith [ht.2, hβ1 0]
  have hf0 : f t 0 = t := by
    show 0 + β 0 * (t / β 0) = t
    rw [zero_add, mul_div_cancel₀ _ hβ0.ne']
  have hfm : StrictMono (f t) := hβm _ ⟨hs0, hs1.trans (by norm_num)⟩
  have hfs : ContDiff ℝ ∞ (f t) := contDiff_id.add (hβ.mul contDiff_const)
  have hfn : ∀ u, 0 ≤ u → 0 ≤ f t u := fun u hu => add_nonneg hu (mul_nonneg (hβn u) hs0)
  have hfd : ∀ u, deriv (f t) u ≠ 0 := fun u => by
    have h₁ := (hβ.differentiable (by simp) u).hasDerivAt
    have h₂ : ∀ s, HasDerivAt (fun u => u + β u * s) (1 + deriv β u * s) u := fun s =>
      (hasDerivAt_id u).add (h₁.mul_const s)
    have h₃ := (hβm 1 ⟨zero_le_one, le_rfl⟩).monotone.deriv_nonneg (x := u)
    rw [(h₂ 1).deriv, mul_one] at h₃
    rw [(h₂ (t / β 0)).deriv]
    nlinarith
  have hΦ : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞
      (fun p : EuclideanHalfSpace 1 × (𝓡∂ (m + 1)).boundary X =>
        (halfLineMk (f t (halfLineCoord p.1)), p.2)) :=
    (contMDiff_halfLineMk_comp (hfs.contMDiff.comp (contMDiff_halfLineCoord.comp contMDiff_fst))
      fun p => hfn _ (halfLineCoord_nonneg p.1)).prodMk contMDiff_snd
  have hle : ∀ v, t ≤ 1 - θ v ↔ t ≤ v := fun v => by
    rcases le_or_gt v (1 / 4) with h | h
    · rw [hθs v h]
    · exact iff_of_true (ht4.trans (hθb v h)).le (ht4.trans h).le
  have heq : ∀ v, 1 - θ v = t ↔ v = t := fun v => by
    rcases le_or_gt v (1 / 4) with h | h
    · rw [hθs v h]
    · exact iff_of_false (ht4.trans (hθb v h)).ne' (ht4.trans h).ne'
  have hψt : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞
      (fun x => shift c (collarFun c β) (halfLineMk (t / β 0), x)) :=
    hψs.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨hψt, fun x y hxy => ?_, fun x => ?_, ?_, fun x => ?_⟩
  · by_cases hx : x ∈ range c <;> by_cases hy : y ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      obtain ⟨q', rfl⟩ := hy
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hci ((hψc t ht0 q).symm.trans (hxy.trans (hψc t ht0 q'))))
      have h₃ := congrArg halfLineCoord h₁
      rw [halfLineCoord_mk_of_nonneg (hfn _ (halfLineCoord_nonneg _)),
        halfLineCoord_mk_of_nonneg (hfn _ (halfLineCoord_nonneg _))] at h₃
      exact congrArg c (Prod.ext (halfLine_ext (hfm.injective h₃)) h₂)
    · obtain ⟨q, rfl⟩ := hx
      exact absurd ⟨_, (hψc t ht0 q).symm.trans (hxy.trans (hψo t y hy))⟩ hy
    · obtain ⟨q, rfl⟩ := hy
      exact absurd ⟨_, (hψc t ht0 q).symm.trans (hxy.symm.trans (hψo t x hx))⟩ hx
    · exact (hψo t x hx).symm.trans (hxy.trans (hψo t y hy))
  · by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      have h₁ : (fun x => shift c (collarFun c β) (halfLineMk (t / β 0), x)) ∘ c =
          c ∘ fun p => (halfLineMk (f t (halfLineCoord p.1)), p.2) := funext (hψc t ht0)
      have h₂ := mfderiv_comp q (hψt.mdifferentiableAt (x := c q) (by simp))
        ((hc q).mdifferentiableAt (by simp))
      have h₃ := mfderiv_comp q ((hc _).mdifferentiableAt (by simp))
        (hΦ.mdifferentiableAt (x := q) (by simp))
      have h₄ : ∀ g g' : EuclideanHalfSpace 1 × (𝓡∂ (m + 1)).boundary X → X, g = g' →
          ∀ v w, mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) g q v =
            mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) g q w →
          mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) g' q v =
            mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) g' q w := by
        rintro g _ rfl v w h
        exact h
      have h₅ := h₄ _ _ h₁
      rw [h₂, h₃] at h₅
      have h₆ := (((hc (halfLineMk (f t (halfLineCoord q.1)), q.2)).mfderivToContinuousLinearEquiv
        (by simp)).injective).comp (injective_mfderiv_halfLineMk_prod hfs hfn hfd q)
      exact Injective.of_comp_right (fun v w h => h₆ (h₅ v w h))
        ((hc q).mfderivToContinuousLinearEquiv (by simp)).surjective
    · have h₁ : (fun x => shift c (collarFun c β) (halfLineMk (t / β 0), x)) =ᶠ[𝓝 x] id := by
        filter_upwards [(isClosed_image_halfLineCoord_le hc.contMDiff.continuous
          (1 / 4)).isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h)] with y hy
        by_cases hr : y ∈ range c
        · obtain ⟨q, rfl⟩ := hr
          have h₂ : 1 / 4 < halfLineCoord q.1 := not_le.1 fun h => hy ⟨q, h, rfl⟩
          refine (hψc t ht0 q).trans (congrArg c (Prod.ext ?_ rfl))
          show halfLineMk (halfLineCoord q.1 + β (halfLineCoord q.1) * (t / β 0)) = q.1
          rw [hβz _ h₂.le, zero_mul, add_zero, halfLineMk_coord]
        · exact hψo t y hr
      rw [h₁.mfderiv_eq, mfderiv_id]
      exact injective_id
  · ext x
    by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      refine Iff.trans ⟨?_, fun h => ?_⟩ ((hle (halfLineCoord q.1)).symm.trans
        (iff_of_eq (congrArg (t ≤ ·) (hHc q).symm)))
      · rintro ⟨x, hx⟩
        obtain ⟨q', rfl⟩ : x ∈ range c := by
          by_contra hr
          exact hr ⟨q, hx.symm.trans (hψo t x hr)⟩
        have h₁ := congrArg (fun p => halfLineCoord p.1) (hci ((hψc t ht0 q').symm.trans hx))
        exact (hf0.symm.trans_le (hfm.monotone (halfLineCoord_nonneg q'.1))).trans_eq
          ((halfLineCoord_mk_of_nonneg (hfn _ (halfLineCoord_nonneg _))).symm.trans h₁)
      · obtain ⟨u, hu, huv⟩ :
            halfLineCoord q.1 ∈ f t '' Icc 0 (max (halfLineCoord q.1) (1 / 4)) := by
          refine intermediate_value_Icc (le_max_of_le_right (by norm_num))
            hfs.continuous.continuousOn ⟨hf0.trans_le h, ?_⟩
          exact (le_max_left _ _).trans (le_add_of_nonneg_right (mul_nonneg (hβn _) hs0))
        refine ⟨c (halfLineMk u, q.2), (hψc t ht0 _).trans (congrArg c (Prod.ext ?_ rfl))⟩
        show halfLineMk (f t (halfLineCoord (halfLineMk u))) = q.1
        rw [halfLineCoord_mk_of_nonneg hu.1, huv, halfLineMk_coord]
    · exact ⟨fun _ => (ht4.le.trans (by norm_num)).trans_eq (hHo x hx).symm,
        fun _ => ⟨x, hψo t x hx⟩⟩
  · by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      have h₁ : 1 - collarFun c θ (shift c (collarFun c β) (halfLineMk (t / β 0), c q)) =
          1 - θ (f t (halfLineCoord q.1)) := by
        rw [hψc t ht0, hHc, halfLineCoord_mk_of_nonneg (hfn _ (halfLineCoord_nonneg _))]
      rw [hbd]
      exact (iff_of_eq (congrArg (· = t) h₁)).trans ((heq _).trans
        ⟨fun h => hfm.injective (h.trans hf0.symm), fun h => by rw [h, hf0]⟩)
    · refine ⟨fun h => ?_, fun h => absurd h
        ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hbo x hx))⟩
      have h₁ := h.symm.trans
        ((congrArg (fun z => 1 - collarFun c θ z) (hψo t x hx)).trans (hHo x hx))
      linarith

end Manifold
