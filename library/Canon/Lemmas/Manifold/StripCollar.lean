import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.CircleExp

/-!
# A collar from strip coordinates

Let `F` be a subset of a vector space with a structure of manifold for which the inclusion is a
smooth domain, and suppose that a neighbourhood of a closed curve in `F` is parametrised by a
half-open strip: a smooth map `β` of `[0, ε) × ℝ`, periodic of period `2π` in the second
variable and injective modulo the period, with a smooth function `h` that recovers the first
coordinate and local smooth functions `θ` that recover the second one.  Then
`(s, z) ↦ β (ε s / (1 + s), arg z)` is an injective local diffeomorphism of the product
`[0, ∞) × S¹` of the half line and the circle into `F`
(`Manifold.IsSmoothDomain.exists_collar_of_strip`): its local inverse is
`y ↦ (h y / (ε - h y), exp (i θ y))`.

## Main results

* `Manifold.contMDiffAt_collarStrip`: the change of coordinates
  `(s, z) ↦ (ε s / (1 + s), t)`, with `t` a branch of the argument of `z`, is smooth.
* `Manifold.IsSmoothDomain.exists_collar_of_strip`: a collar from strip coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Real

namespace Manifold

/-- The map `(s, z) ↦ (ε s / (1 + s), t)` from the product of the half line and the circle to
the plane, with `t` the branch of the argument of `z` centred at `z₀`, is smooth at the points
`(s, z₀)`. -/
theorem contMDiffAt_collarStrip (ε : ℝ) (p : EuclideanHalfSpace 1 × Circle) :
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun q : EuclideanHalfSpace 1 × Circle =>
        (ε * halfLineCoord q.1 / (1 + halfLineCoord q.1), circleSection p.2 q.2)) p := by
  have hfst : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 1) ∞
      (Prod.fst : EuclideanHalfSpace 1 × Circle → EuclideanHalfSpace 1) := contMDiff_fst
  have hsnd : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡 1) ∞
      (Prod.snd : EuclideanHalfSpace 1 × Circle → Circle) := contMDiff_snd
  refine ContMDiffAt.prodMk_space ?_ ?_
  · have h1 : ContDiffAt ℝ ∞ (fun s : ℝ => ε * s / (1 + s)) (halfLineCoord p.1) :=
      (contDiffAt_const.mul contDiffAt_id).div (contDiffAt_const.add contDiffAt_id)
        (by linarith [halfLineCoord_nonneg p.1])
    exact h1.contMDiffAt.comp p ((contMDiff_halfLineCoord.comp hfst) p)
  · exact (contMDiffAt_circleSection p.2).comp p (hsnd p)

section Collar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : Set V} [ChartedSpace H F]

/-- **A collar from strip coordinates.**  Let `F` be a smooth domain of a vector space, `β` a
smooth map of the half-open strip `[0, ε) × ℝ` into `F`, periodic of period `2π` in the second
variable and injective modulo the period, and `h` a smooth function with `h (β (s, t)) = s`.
Suppose that near every point of `F ∩ U`, for an open set `U` that contains the image of the
strip, a smooth function `θ` gives a second coordinate: `β (h y, θ y) = y`.  Then
`(s, z) ↦ β (ε s / (1 + s), arg z)` is an injective local diffeomorphism of the product of the
half line and the circle into `F`. -/
theorem IsSmoothDomain.exists_collar_of_strip
    (hsd : IsSmoothDomain I (Subtype.val : F → V)) {ε : ℝ} {β : ℝ × ℝ → V} {h : V → ℝ}
    {U : Set V} (hε : 0 < ε) (hU : IsOpen U) (hβ : ContDiffOn ℝ ∞ β (Ico 0 ε ×ˢ univ))
    (hper : ∀ s t, β (s, t + 2 * π) = β (s, t))
    (hmem : ∀ s t, 0 ≤ s → s < ε → β (s, t) ∈ F ∩ U ∧ h (β (s, t)) = s)
    (hinj : ∀ s t t', 0 ≤ s → s < ε → β (s, t) = β (s, t') → ∃ k : ℤ, t - t' = k * (2 * π))
    (hh : ContDiff ℝ ∞ h)
    (hloc : ∀ x ∈ F ∩ U, 0 ≤ h x ∧ h x < ε ∧
      ∃ W ∈ 𝓝 x, ∃ θ : V → ℝ, ContDiffOn ℝ ∞ θ W ∧ ∀ y ∈ F ∩ W, β (h y, θ y) = y) :
    ∃ c : EuclideanHalfSpace 1 × Circle → F,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) I ∞ c ∧ Function.Injective c ∧
      ∀ p, (c p : V) =
        β (ε * halfLineCoord p.1 / (1 + halfLineCoord p.1), Complex.arg p.2) := by
  -- the change of parameter `s ↦ ε s / (1 + s)` from `[0, ∞)` onto `[0, ε)`
  have hκ : ∀ a : EuclideanHalfSpace 1, 0 ≤ ε * halfLineCoord a / (1 + halfLineCoord a) ∧
      ε * halfLineCoord a / (1 + halfLineCoord a) < ε := by
    intro a
    have hs := halfLineCoord_nonneg a
    have h1 : 0 < 1 + halfLineCoord a := by linarith
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ h1]
    nlinarith
  have hκinv : ∀ u : ℝ, u < ε → ε * (u / (ε - u)) / (1 + u / (ε - u)) = u := by
    intro u hu
    have h1 : ε - u ≠ 0 := by linarith
    have h3 : 1 + u / (ε - u) = ε / (ε - u) := by
      field_simp
      ring
    rw [h3, mul_div_assoc', div_div_div_cancel_right₀ h1, mul_div_cancel_left₀ _ hε.ne']
  -- the collar, and its independence of the choice of the argument
  let c : EuclideanHalfSpace 1 × Circle → F := fun p =>
    ⟨β (ε * halfLineCoord p.1 / (1 + halfLineCoord p.1), Complex.arg p.2),
      (hmem _ _ (hκ p.1).1 (hκ p.1).2).1.1⟩
  have hβper : ∀ (s : ℝ) {t t' : ℝ}, Circle.exp t = Circle.exp t' → β (s, t) = β (s, t') :=
    fun s t t' htt => eq_of_circleExp_eq (γ := fun t => β (s, t)) (fun t => hper s t) htt
  -- the collar is smooth as a map into the vector space
  have hcs : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, V) ∞ (Subtype.val ∘ c) := by
    intro p
    have h1 : Subtype.val ∘ c = β ∘ fun q : EuclideanHalfSpace 1 × Circle =>
        (ε * halfLineCoord q.1 / (1 + halfLineCoord q.1), circleSection p.2 q.2) := by
      funext q
      exact hβper _ ((Circle.exp_arg q.2).trans (circleExp_circleSection p.2 q.2).symm)
    rw [h1]
    have h2 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) ∞ β (Ico 0 ε ×ˢ univ)
        (ε * halfLineCoord p.1 / (1 + halfLineCoord p.1), circleSection p.2 p.2) :=
      hβ.contMDiffOn _ (mem_prod.2 ⟨hκ p.1, mem_univ _⟩)
    exact contMDiffWithinAt_univ.1 (h2.comp p (contMDiffAt_collarStrip ε p).contMDiffWithinAt
      fun q _ => mem_prod.2 ⟨hκ q.1, mem_univ _⟩)
  have hcc : Continuous c := Continuous.subtype_mk hcs.continuous _
  -- the collar is injective
  have hci : Function.Injective c := by
    rintro ⟨a, z⟩ ⟨a', z'⟩ hp
    have h0 : β (ε * halfLineCoord a / (1 + halfLineCoord a), Complex.arg z) =
        β (ε * halfLineCoord a' / (1 + halfLineCoord a'), Complex.arg z') :=
      congrArg Subtype.val hp
    have h1 := congrArg h h0
    rw [(hmem _ _ (hκ a).1 (hκ a).2).2, (hmem _ _ (hκ a').1 (hκ a').2).2,
      div_eq_div_iff (by linarith [halfLineCoord_nonneg a])
        (by linarith [halfLineCoord_nonneg a'])] at h1
    have h2 : a = a' := halfLine_ext (by
      have h3 : ε * (halfLineCoord a - halfLineCoord a') = 0 := by linarith
      linarith [(mul_eq_zero.1 h3).resolve_left hε.ne'])
    subst h2
    obtain ⟨k, hk⟩ := hinj _ _ _ (hκ a).1 (hκ a).2 h0
    have h3 : Circle.exp (Complex.arg z) = Circle.exp (Complex.arg z') :=
      Circle.exp_eq_exp.2 ⟨k, by linarith⟩
    rw [Circle.exp_arg, Circle.exp_arg] at h3
    rw [h3]
  refine ⟨c, fun p₀ => ?_, hci, fun p => rfl⟩
  -- a local inverse near the image of `p₀`
  have hp₀ := (hmem _ (Complex.arg p₀.2) (hκ p₀.1).1 (hκ p₀.1).2).1
  obtain ⟨-, -, W, hW, θ, hθ, hθβ⟩ := hloc _ hp₀
  let γ : F → EuclideanHalfSpace 1 × Circle := fun y =>
    (halfLineMk (h y / (ε - h y)), Circle.exp (θ y))
  have hO : IsOpen (Subtype.val ⁻¹' (interior W ∩ U) : Set F) :=
    (isOpen_interior.inter hU).preimage continuous_subtype_val
  have hquot : ∀ y : F, (y : V) ∈ interior W ∩ U → 0 ≤ h y / (ε - h y) := by
    intro y hy
    obtain ⟨hy0, hy1, -⟩ := hloc y ⟨y.2, hy.2⟩
    exact div_nonneg hy0 (by linarith)
  have hr : ∀ y : F, (y : V) ∈ interior W ∩ U → c (γ y) = y := by
    intro y hy
    obtain ⟨hy0, hy1, -⟩ := hloc y ⟨y.2, hy.2⟩
    apply Subtype.ext
    change β (ε * halfLineCoord (halfLineMk (h y / (ε - h y))) /
      (1 + halfLineCoord (halfLineMk (h y / (ε - h y)))), Complex.arg (Circle.exp (θ y))) = y
    rw [halfLineCoord_mk_of_nonneg (hquot y hy), hκinv _ hy1, hβper _ (Circle.exp_arg _)]
    exact hθβ y ⟨y.2, interior_subset hy.1⟩
  refine hsd.isLocalDiffeomorphAt (γ := γ) (S := c ⁻¹' (Subtype.val ⁻¹' (interior W ∩ U)))
    (hO.preimage hcc) hO (fun _ hp => hp) (fun y hy => ?_) (fun p hp => hci (hr _ hp))
    (fun y hy => hr y hy) hcs.contMDiffOn ?_ ⟨mem_interior_iff_mem_nhds.2 hW, hp₀.2⟩
  · exact mem_preimage.2 (mem_preimage.2 ((hr y hy).symm ▸ hy))
  · -- the local inverse is smooth
    refine ContMDiffOn.prodMk ?_ ?_
    · rw [contMDiffOn_iff_halfLineCoord_comp]
      have hq : ContMDiffOn I 𝓘(ℝ) ∞ (fun y : F => h y / (ε - h y))
          (Subtype.val ⁻¹' (interior W ∩ U)) := by
        intro y hy
        obtain ⟨hy0, hy1, -⟩ := hloc y ⟨y.2, hy.2⟩
        have h1 : ContDiffAt ℝ ∞ (fun u : ℝ => u / (ε - u)) (h y) :=
          contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id) (by linarith)
        have h2 : ContMDiff I 𝓘(ℝ) ∞ (fun y : F => h (y : V)) :=
          hh.contMDiff.comp hsd.contMDiff
        exact (h1.contMDiffAt.comp y (h2 y)).contMDiffWithinAt
      exact hq.congr fun y hy => halfLineCoord_mk_of_nonneg (hquot y hy)
    · have hθ' : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ) ∞ θ (interior W ∩ U) :=
        (hθ.mono (inter_subset_left.trans interior_subset)).contMDiffOn
      exact contMDiff_circleExp.comp_contMDiffOn
        (hθ'.comp hsd.contMDiff.contMDiffOn fun y hy => hy)

end Collar

end Manifold
