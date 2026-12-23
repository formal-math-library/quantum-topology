/-
An orientation of the interior of a manifold with boundary extends to the whole manifold.
-/
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Sign

/-!
# Extending orientations from open subsets

An orientation of an open subset that meets small neighbourhoods of every point in nonempty
preconnected sets is the restriction of an orientation of the manifold: read in the chart at a
point, the sign of the orientation at the nearby points of the subset does not vary.

## Main results

* `ShortProofs.TVInvariance.exists_orientation_extend`: the extension.
* `ShortProofs.TVInvariance.exists_orientation_of_interior`: the case of the interior.
-/

open Set Filter Module TopologicalSpace
open scoped Manifold Topology ContDiff

noncomputable section

namespace ShortProofs.TVInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

omit [FiniteDimensional ℝ E] in
/-- The determinants of the changes of coordinates at one point multiply. -/
theorem det_tangentCoordChange_comp {a b c y : M} (ha : y ∈ (chartAt H a).source)
    (hb : y ∈ (chartAt H b).source) (hc : y ∈ (chartAt H c).source) :
    (tangentCoordChange I b c y).det * (tangentCoordChange I a b y).det =
      (tangentCoordChange I a c y).det := by
  have h : (tangentCoordChange I b c y).comp (tangentCoordChange I a b y) =
      tangentCoordChange I a c y := by
    ext1 v
    refine tangentCoordChange_comp (I := I) (v := v) ?_
    simp only [extChartAt_source]
    exact ⟨⟨ha, hb⟩, hc⟩
  simpa [ContinuousLinearMap.det, LinearMap.det_comp] using congrArg ContinuousLinearMap.det h

/-- An orientation of an open subset whose traces on small neighbourhoods of every point are
preconnected and nonempty extends to the manifold. -/
theorem exists_orientation_extend (U : Opens M)
    (hU : ∀ x : M, ∀ N ∈ 𝓝 x, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ N ∧
      IsPreconnected (V ∩ U) ∧ (V ∩ U).Nonempty)
    (oU : Manifold.Orientation I U) :
    ∃ o : Manifold.Orientation I M, ∀ x : U, o.toFun x = oU.toFun x := by
  classical
  set θ : _root_.Orientation ℝ E (Fin (finrank ℝ E)) := (finBasis ℝ E).orientation
  let s : M → ℝ := fun x => if hx : x ∈ U then oU.sign θ ⟨x, hx⟩ else 1
  have hs : ∀ x, s x = 1 ∨ s x = -1 := fun x => by
    simp only [s]
    split
    · rw [Manifold.Orientation.sign]
      split <;> simp
    · exact Or.inl rfl
  let D : M → M → ℝ := fun x x₀ => (tangentCoordChange I x x₀ x).det
  have hDself : ∀ x, D x x = 1 := fun x => by
    have h : tangentCoordChange I x x x = ContinuousLinearMap.id ℝ E :=
      ContinuousLinearMap.ext fun v => tangentCoordChange_self (mem_extChartAt_source x)
    show (tangentCoordChange I x x x).det = 1
    rw [h]
    simp [ContinuousLinearMap.det]
  choose V hVo hxV hVsub hVpre hVne using fun x =>
    hU x _ ((chartAt H x).open_source.mem_nhds (mem_chart_source H x))
  -- the product of the sign and the determinant does not vary on `V x₀ ∩ U`
  let f : M → M → ℝ := fun x₀ x => s x * D x x₀
  have hloc : ∀ x₀, ∀ x₁ ∈ V x₀ ∩ U, ∀ᶠ x in 𝓝 x₁, 0 < f x₀ x * f x₀ x₁ := by
    intro x₀ x₁ hx₁
    have hx₁U : x₁ ∈ U := hx₁.2
    have h₁ : ∀ᶠ x in 𝓝 x₁, 0 < s x * s x₁ * D x x₁ := by
      have h := oU.eventually_sign_mul_det_pos θ ⟨x₁, hx₁U⟩
      have hm := U.2.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x₁, hx₁U⟩
      refine Filter.mem_of_superset (hm ▸ image_mem_map h) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx' : 0 < oU.sign θ x * oU.sign θ ⟨x₁, hx₁U⟩ *
          (tangentCoordChange I x ⟨x₁, hx₁U⟩ x).det := hx
      rw [Manifold.tangentCoordChange_opens] at hx'
      simpa only [s, D, dif_pos x.2, dif_pos hx₁U, Subtype.coe_eta, Set.mem_ofPred_eq] using hx'
    filter_upwards [h₁, Manifold.eventually_det_tangentCoordChange_mul_pos (I := I)
      (mem_chart_source H x₁) (hVsub x₀ hx₁.1),
      (chartAt H x₁).open_source.mem_nhds (mem_chart_source H x₁),
      (chartAt H x₀).open_source.mem_nhds (hVsub x₀ hx₁.1)] with x h₁ h₂ h₃ h₄
    have e : (tangentCoordChange I x₁ x₀ x).det * D x x₁ = D x x₀ :=
      det_tangentCoordChange_comp (mem_chart_source H x) h₃ h₄
    have := mul_pos h₁ h₂
    simp only [f, ← e]
    calc (0 : ℝ) < _ := this
      _ = _ := by simp only [D]; ring
  have hconst : ∀ x₀, ∀ x ∈ V x₀ ∩ U, ∀ y ∈ V x₀ ∩ U, 0 < f x₀ x * f x₀ y := by
    intro x₀ x hx y hy
    have hne : ∀ z ∈ V x₀ ∩ U, f x₀ z ≠ 0 := fun z hz h0 => by
      have := (hloc x₀ z hz).self_of_nhds
      simp [h0] at this
    by_contra hneg
    have hpp : ∀ a b c : ℝ, 0 < a * b → 0 < b * c → 0 < a * c := fun a b c h h' => by
      refine pos_of_mul_pos_left (b := b * b) ?_ (mul_self_nonneg b)
      calc (0 : ℝ) < a * b * (b * c) := mul_pos h h'
        _ = _ := by ring
    have hpn : ∀ a b c : ℝ, 0 < a * b → b * c < 0 → a * c < 0 := fun a b c h h' => by
      have := hpp a b (-c) h (by linarith [mul_neg b c])
      linarith [mul_neg a c]
    obtain ⟨z, hz, hz₁, hz₂⟩ := hVpre x₀
      {z | ∃ W : Set M, IsOpen W ∧ z ∈ W ∧ ∀ w ∈ W ∩ (V x₀ ∩ U), 0 < f x₀ w * f x₀ x}
      {z | ∃ W : Set M, IsOpen W ∧ z ∈ W ∧ ∀ w ∈ W ∩ (V x₀ ∩ U), f x₀ w * f x₀ x < 0}
      (isOpen_iff_forall_mem_open.2 fun z ⟨W, hW, hzW, h⟩ =>
        ⟨W, fun w hw => ⟨W, hW, hw, h⟩, hW, hzW⟩)
      (isOpen_iff_forall_mem_open.2 fun z ⟨W, hW, hzW, h⟩ =>
        ⟨W, fun w hw => ⟨W, hW, hw, h⟩, hW, hzW⟩)
      (fun z hz => by
        obtain ⟨W, hWsub, hW, hzW⟩ := mem_nhds_iff.1 (hloc x₀ z hz)
        rcases (mul_ne_zero (hne z hz) (hne x hx)).lt_or_gt with h | h
        · exact Or.inr ⟨W, hW, hzW, fun w hw => hpn _ _ _ (hWsub hw.1) h⟩
        · exact Or.inl ⟨W, hW, hzW, fun w hw => hpp _ _ _ (hWsub hw.1) h⟩)
      ⟨x, hx, by
        obtain ⟨W, hWsub, hW, hzW⟩ := mem_nhds_iff.1 (hloc x₀ x hx)
        exact ⟨W, hW, hzW, fun w hw => hWsub hw.1⟩⟩
      ⟨y, hy, by
        obtain ⟨W, hWsub, hW, hzW⟩ := mem_nhds_iff.1 (hloc x₀ y hy)
        refine ⟨W, hW, hzW, fun w hw => hpn _ _ _ (hWsub hw.1) ?_⟩
        rw [mul_comm]
        exact lt_of_le_of_ne (not_lt.1 hneg) (mul_ne_zero (hne x hx) (hne y hy))⟩
    obtain ⟨W₁, -, hzW₁, h₁⟩ := hz₁
    obtain ⟨W₂, -, hzW₂, h₂⟩ := hz₂
    exact lt_asymm (h₁ z ⟨hzW₁, hz⟩) (h₂ z ⟨hzW₂, hz⟩)
  choose y₀ hy₀ using hVne
  let ε : M → ℝ := fun x => f x (y₀ x)
  have hεf : ∀ x, ∀ z ∈ V x ∩ U, 0 < ε x * f x z := fun x z hz => hconst x _ (hy₀ x) z hz
  have hε : ∀ x₀ : M,
      ∀ᶠ x in 𝓝 x₀, 0 < ε x * ε x₀ * (tangentCoordChange I x x₀ x).det := fun x₀ => by
    filter_upwards [(hVo x₀).mem_nhds (hxV x₀)] with x hx
    have hN : V x ∩ V x₀ ∩ {y | 0 < (tangentCoordChange I x x₀ y).det * D x x₀} ∈ 𝓝 x :=
      inter_mem (inter_mem ((hVo x).mem_nhds (hxV x)) ((hVo x₀).mem_nhds hx))
        (Manifold.eventually_det_tangentCoordChange_mul_pos (I := I) (mem_chart_source H x)
          (hVsub x₀ hx))
    obtain ⟨W, -, -, hWsub, -, y, hyW, hyU⟩ := hU x _ hN
    obtain ⟨⟨hyx, hyx₀⟩, hdet⟩ := hWsub hyW
    have e : (tangentCoordChange I x x₀ y).det * D y x = D y x₀ :=
      det_tangentCoordChange_comp (mem_chart_source H y) (hVsub x hyx) (hVsub x₀ hyx₀)
    have h1 := hεf x y ⟨hyx, hyU⟩
    have h2 := hεf x₀ y ⟨hyx₀, hyU⟩
    have h3 := mul_pos (mul_pos h1 h2) hdet
    simp only [f, ← e] at h3
    have key : ε x * ε x₀ * D x x₀ * (s y * D y x * (tangentCoordChange I x x₀ y).det) ^ 2 > 0 := by
      calc (0 : ℝ) < _ := h3
        _ = _ := by ring
    exact pos_of_mul_pos_left key (sq_nonneg _)
  obtain ⟨o, ho⟩ := Manifold.Orientation.exists_of_sign θ ε hε
  refine ⟨o, fun x => ?_⟩
  have h := hεf x x ⟨hxV x, x.2⟩
  have hsx : s x = oU.sign θ x := dif_pos x.2
  rw [show f x x = s x by simp [f, hDself], hsx] at h
  rw [ho]
  have hne : θ ≠ -θ := Module.Ray.ne_neg_self θ
  by_cases hx : @Eq (_root_.Orientation ℝ E (Fin (finrank ℝ E))) (oU.toFun x) θ
  · rw [Manifold.Orientation.sign_of_eq hx, mul_one] at h
    rw [if_pos h]
    exact hx.symm
  · rw [Manifold.Orientation.sign_of_ne hx, mul_neg_one, neg_pos] at h
    rw [if_neg h.not_gt]
    exact ((_root_.Orientation.eq_or_eq_neg _ θ (by simp)).resolve_left hx).symm

/-- An orientation of the interior of a manifold with boundary extends to the manifold. -/
theorem exists_orientation_of_interior {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [IsManifold (𝓡∂ n) 1 M]
    (U : Opens M) (hU : (U : Set M) = (𝓡∂ n).interior M)
    (oU : Manifold.Orientation (𝓡∂ n) U) :
    ∃ o : Manifold.Orientation (𝓡∂ n) M, ∀ x : U, o.toFun x = oU.toFun x := by
  refine exists_orientation_extend U (fun x N hN => ?_) oU
  obtain ⟨B, hB, hxB, hBN, hpre⟩ := Manifold.HalfSpace.exists_isOpen_isPreconnected_inter_interior (n := n) x hN
  refine ⟨B, hB, hxB, hBN, by rwa [hU], ?_⟩
  obtain ⟨y, hy, hyB⟩ := ((𝓡∂ n).dense_interior (M := M)).exists_mem_open hB ⟨x, hxB⟩
  exact ⟨y, hyB, hU ▸ hy⟩

end ShortProofs.TVInvariance
