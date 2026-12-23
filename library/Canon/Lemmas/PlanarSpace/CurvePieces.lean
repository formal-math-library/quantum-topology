/-
Short arcs of a Jordan curve, and the pieces of a Jordan curve in an open set.
-/
import Canon.Lemmas.Jordan.CurveInDisc
import Canon.Lemmas.Jordan.Mesh

/-!
# Pieces of Jordan curves

Facts on a Jordan curve in an arbitrary space.

* `Jordan.IsJordanCurve.exists_forall_isArc_subset_ball`: two points of the curve that are close to
  each other bound a short arc of it.
* `Jordan.IsJordanCurve.exists_finite_forall_dist_lt`: finitely many points of the curve meet every
  connected part of it that is not short.
* `Jordan.IsJordanCurve.exists_isArc_component`: if at least two points of the curve lie outside an
  open set, each component of its part in the open set is an arc without its end points, which lie
  outside the open set.
-/

open Set Metric Topology

namespace Jordan

/-- **Nearby points of a Jordan curve bound a short arc of the curve**, in any metric space. -/
theorem IsJordanCurve.exists_forall_isArc_subset_ball {Z : Type*} [MetricSpace Z] {J : Set Z}
    (hJ : IsJordanCurve J) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ J, ∀ q ∈ J, p ≠ q → dist p q < δ →
      ∃ J₁ J₂ : Set Z, IsArc J₁ p q ∧ IsArc J₂ p q ∧ J₁ ∪ J₂ = J ∧ J₁ ∩ J₂ = {p, q} ∧
        J₁ ⊆ ball p ε := by
  obtain ⟨γ, hγ, hinj, rfl⟩ := hJ
  -- the statement for the unit circle
  let e : Circle → ℂ := fun z => z
  have hec : Continuous e := continuous_subtype_val
  have hei : Function.Injective e := Subtype.val_injective
  have hS : IsJordanCurve (range e) := ⟨e, hec, hei, rfl⟩
  obtain ⟨η, hη, hηγ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hγ) ε hε
  obtain ⟨θ, hθ, harc⟩ := hS.exists_forall_exists_isArc_subset_ball hη
  -- points of the curve that are close to each other have close parameters
  obtain ⟨δ, hδ, hδθ⟩ : ∃ δ > 0, ∀ x y : Circle, dist (γ x) (γ y) < δ → dist x y < θ := by
    by_contra! hcon
    have hK : IsCompact {x : Circle × Circle | θ ≤ dist x.1 x.2} :=
      (isClosed_le continuous_const continuous_dist).isCompact
    obtain ⟨x₀, y₀, -, h₀⟩ := hcon 1 one_pos
    obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn ⟨(x₀, y₀), h₀⟩
      (f := fun x : Circle × Circle => dist (γ x.1) (γ x.2)) (by fun_prop)
    have hpos : 0 < dist (γ m.1) (γ m.2) := by
      rw [dist_pos]
      intro h
      have h1 : θ ≤ dist m.1 m.2 := hm
      rw [hinj h, dist_self] at h1
      linarith
    obtain ⟨x, y, hxy, h⟩ := hcon _ hpos
    exact absurd hxy (not_lt.2 (hmin (a := (x, y)) h))
  refine ⟨δ, hδ, ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne hdist
  have hxy : x ≠ y := fun h => hne (h ▸ rfl)
  obtain ⟨A, B, hA, hB, hun, hint, hsub⟩ := harc (e x) ⟨x, rfl⟩ (e y) ⟨y, rfl⟩
    (fun h => hxy (hei h)) (hδθ x y hdist)
  -- carried to the curve
  have hAS : A ⊆ range e := hun ▸ subset_union_left
  have hBS : B ⊆ range e := hun ▸ subset_union_right
  let g : ℂ → Z := γ ∘ Function.invFun e
  have hinv : ∀ z, Function.invFun e (e z) = z := Function.leftInverse_invFun hei
  have hg : ∀ z, g (e z) = γ z := fun z => congrArg γ (hinv z)
  have hgc : ContinuousOn g (range e) := by
    have h1 : ContinuousOn (Function.invFun e) (range e) := by
      have h2 := continuousOn_invFunOn isCompact_univ hec.continuousOn hei.injOn
      rw [image_univ] at h2
      refine h2.congr ?_
      rintro _ ⟨z, rfl⟩
      rw [hinv]
      exact (hei.injOn.leftInvOn_invFunOn (mem_univ z)).symm
    exact hγ.comp_continuousOn h1
  have hgi : InjOn g (range e) := by
    rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ h
    rw [hg, hg] at h
    rw [hinj h]
  refine ⟨g '' A, g '' B, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hg] using hA.image (hgc.mono hAS) (hgi.mono hAS)
  · simpa only [hg] using hB.image (hgc.mono hBS) (hgi.mono hBS)
  · rw [← image_union, hun, ← range_comp]
    exact congrArg range (funext hg)
  · rw [← hgi.image_inter hAS hBS, hint, image_pair, hg, hg]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, rfl⟩ := hAS hz
    rw [hg]
    exact hηγ (hsub hz)

/-- **Finitely many points meet every long part of a Jordan curve.** -/
theorem IsJordanCurve.exists_finite_forall_dist_lt {Z : Type*} [MetricSpace Z] {C : Set Z}
    (hC : IsJordanCurve C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : Set Z, G.Finite ∧ ∀ E ⊆ C, IsPreconnected E → Disjoint E G →
      ∀ x ∈ E, ∀ y ∈ E, dist x y < δ := by
  obtain ⟨γ, hγ, hγi, rfl⟩ := hC
  let f : ℝ → Z := fun t => γ (Circle.exp t)
  have hf : Continuous f := by fun_prop
  have hper : ∀ t, f (t + 2 * Real.pi) = f t := fun t => by
    show γ (Circle.exp (t + 2 * Real.pi)) = _
    rw [Circle.periodic_exp]
  have hfi : ∀ {a b : ℝ}, b - a < 2 * Real.pi → InjOn f (Icc a b) := fun {a b} hab s hs t ht h =>
    Circle.exp_injOn_Icc hab hs ht (hγi h)
  have hpi := Real.pi_pos
  -- uniform continuity
  obtain ⟨w, hw, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).uniformContinuousOn_of_continuous
      hf.continuousOn) δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / w)
  have hN0 : (0 : ℝ) < N := (div_pos (by positivity) hw).trans hN
  set r : ℝ := 2 * Real.pi / N with hr
  have hr0 : 0 < r := by positivity
  have hrw : r < w := by rwa [hr, div_lt_comm₀ hN0 hw]
  have hrN : N * r = 2 * Real.pi := by rw [hr, mul_div_cancel₀ _ hN0.ne']
  refine ⟨(fun k : ℕ => f (k * r)) '' Iic N, (finite_Iic N).image _, ?_⟩
  intro E hEC hE hEG x hx y hy
  obtain ⟨u, rfl⟩ := hEC hx
  obtain ⟨s₀, rfl⟩ := Circle.exp_surjective u
  obtain ⟨s, hs, hss⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos s₀ 0
  rw [zero_add] at hs
  -- the short arc of the partition that contains `x`
  set k := ⌊s / r⌋₊ with hk
  have hk1 : k * r ≤ s := by
    rw [← le_div_iff₀ hr0]
    exact Nat.floor_le (div_nonneg hs.1 hr0.le)
  have hk2 : s < (k + 1) * r := by
    rw [← div_lt_iff₀ hr0]
    exact Nat.lt_floor_add_one _
  have hkN : k < N := by
    have : (k : ℝ) * r < N * r := hk1.trans_lt (hrN ▸ hs.2)
    exact_mod_cast lt_of_mul_lt_mul_right this hr0.le
  have hkN' : ((k : ℝ) + 1) * r ≤ 2 * Real.pi := by
    rw [← hrN]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkN) hr0.le
  have hG1 : f (k * r) ∈ (fun k : ℕ => f (k * r)) '' Iic N := ⟨k, hkN.le, rfl⟩
  have hG2 : f ((k + 1) * r) ∈ (fun k : ℕ => f (k * r)) '' Iic N :=
    ⟨k + 1, hkN, by push_cast; rfl⟩
  have hk0 : (0 : ℝ) ≤ k * r := by positivity
  have hcov : ∀ z ∈ range γ, z ∈ f '' Icc (k * r) ((k + 1) * r) ∨
      z ∈ f '' Icc ((k + 1) * r) (k * r + 2 * Real.pi) := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨t₀, rfl⟩ := Circle.exp_surjective v
    obtain ⟨t, ht, htt⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos t₀ (k * r)
    rcases le_total t ((k + 1) * r) with h | h
    · exact Or.inl ⟨t, ⟨ht.1, h⟩, congrArg γ htt.symm⟩
    · exact Or.inr ⟨t, ⟨h, ht.2.le⟩, congrArg γ htt.symm⟩
  have hint : ∀ z ∈ E, z ∈ f '' Icc (k * r) ((k + 1) * r) →
      z ∉ f '' Icc ((k + 1) * r) (k * r + 2 * Real.pi) := by
    rintro _ hzE ⟨t, ht, rfl⟩ ⟨t', ht', h⟩
    rcases eq_or_lt_of_le ht'.2 with rfl | hlt
    · rw [hper] at h
      exact disjoint_left.1 hEG hzE (h ▸ hG1)
    · have h1 : t = t' := hfi (a := k * r) (b := t') (by linarith) ⟨ht.1, ht.2.trans ht'.1⟩
        ⟨ht.1.trans (ht.2.trans ht'.1), le_rfl⟩ h.symm
      have h2 : t = (k + 1) * r := le_antisymm ht.2 (h1 ▸ ht'.1)
      exact disjoint_left.1 hEG hzE (h2 ▸ hG2)
  have hxA : γ (Circle.exp s₀) ∈ f '' Icc (k * r) ((k + 1) * r) :=
    ⟨s, ⟨hk1, hk2.le⟩, congrArg γ hss.symm⟩
  have hEA : E ⊆ f '' Icc (k * r) ((k + 1) * r) := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hE _ _
      (isCompact_Icc.image hf).isClosed (isCompact_Icc.image hf).isClosed
      (fun z hz => hcov z (hEC hz))
      (eq_empty_iff_forall_notMem.2 fun z hz => hint z hz.1 hz.2.1 hz.2.2) with h | h
    · exact h
    · exact absurd (h hx) (hint _ hx hxA)
  obtain ⟨t, ht, hxt⟩ := hEA hx
  obtain ⟨t', ht', rfl⟩ := hEA hy
  rw [← hxt]
  refine huc t ⟨hk0.trans ht.1, ht.2.trans hkN'⟩ t' ⟨hk0.trans ht'.1, ht'.2.trans hkN'⟩ ?_
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith [ht.1, ht.2, ht'.1, ht'.2]

/-- **The pieces of a Jordan curve in an open set.** If at least two points of the curve `C` lie
outside the open set `U`, the component of `C ∩ U` at a point is an arc without its end points,
which lie outside `U`, and the rest of the curve is closed. -/
theorem IsJordanCurve.exists_isArc_component {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {C U : Set Z} (hC : IsJordanCurve C) (hU : IsOpen U) (hCU : (C \ U).Nontrivial) {x : Z}
    (hx : x ∈ C ∩ U) :
    ∃ p ∈ C \ U, ∃ q ∈ C \ U, IsArc (connectedComponentIn (C ∩ U) x ∪ {p, q}) p q ∧
      IsClosed (C \ connectedComponentIn (C ∩ U) x) := by
  obtain ⟨γ, hγ, hγi, rfl⟩ := hC
  obtain ⟨⟨w, rfl⟩, hxU⟩ := hx
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
  let f : ℝ → Z := fun t => γ (Circle.exp (θ + t))
  have hf : Continuous f := by fun_prop
  have hf0 : f 0 = γ (Circle.exp θ) := by simp [f]
  have hfi : ∀ {a b : ℝ}, b - a < 2 * Real.pi → InjOn f (Icc a b) := fun {a b} hab s hs t ht h => by
    have := Circle.exp_injOn_Icc (a := θ + a) (b := θ + b) (by linarith)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ (hγi h)
    linarith
  have hper : ∀ t, f (t + 2 * Real.pi) = f t := fun t => by
    show γ (Circle.exp (θ + (t + 2 * Real.pi))) = _
    rw [← add_assoc, Circle.periodic_exp]
  have hsurj : ∀ a, ∀ x ∈ range γ, ∃ t ∈ Ico a (a + 2 * Real.pi), f t = x := by
    rintro a _ ⟨u, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    obtain ⟨t, ht, hst⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos s (θ + a)
    exact ⟨t - θ, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by
      show γ (Circle.exp (θ + (t - θ))) = _
      rw [add_sub_cancel, hst]⟩
  have hfC : ∀ t, f t ∈ range γ := fun t => mem_range_self _
  -- the first and the last time outside the open set
  have hT : IsCompact (Icc 0 (2 * Real.pi) ∩ f ⁻¹' Uᶜ) :=
    isCompact_Icc.inter_right (hU.isClosed_compl.preimage hf)
  have hmem : ∀ x ∈ range γ \ U, ∃ t ∈ Icc 0 (2 * Real.pi) ∩ f ⁻¹' Uᶜ, f t = x := fun x hx => by
    obtain ⟨t, ht, rfl⟩ := hsurj 0 x hx.1
    exact ⟨t, ⟨⟨ht.1, by linarith [ht.2]⟩, hx.2⟩, rfl⟩
  obtain ⟨y, hy, z, hz, hyz⟩ := hCU
  obtain ⟨s, hs, rfl⟩ := hmem y hy
  obtain ⟨t, ht, rfl⟩ := hmem z hz
  obtain ⟨a, haT, ha⟩ := hT.exists_isLeast ⟨s, hs⟩
  obtain ⟨b, hbT, hb⟩ := hT.exists_isGreatest ⟨s, hs⟩
  have hab : a < b := lt_of_le_of_ne (ha hbT) fun h => hyz (by
    rw [le_antisymm (hb hs) (h ▸ ha hs), le_antisymm (hb ht) (h ▸ ha ht)])
  have hpi := Real.pi_pos
  have ha0 : 0 < a := lt_of_le_of_ne haT.1.1 fun h => haT.2 (by
    rw [← h]
    exact hf0 ▸ hxU)
  have hfb : f (b - 2 * Real.pi) = f b := by rw [← hper (b - 2 * Real.pi), sub_add_cancel]
  have hb0 : b < 2 * Real.pi := lt_of_le_of_ne hbT.1.2 fun h => hbT.2 (by
    rw [← hfb, h, sub_self]
    exact hf0 ▸ hxU)
  have hEsub := connectedComponentIn_subset (range γ ∩ U) (γ (Circle.exp θ))
  have hin : f '' Ioo (b - 2 * Real.pi) a ⊆ range γ ∩ U := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hfC t, by_contra fun hcon => ?_⟩
    rcases le_or_gt 0 t with h | h
    · exact absurd (ha ⟨⟨h, by linarith [ht.2]⟩, hcon⟩) (not_le.2 ht.2)
    · have : f (t + 2 * Real.pi) ∉ U := by rwa [hper]
      exact absurd (hb ⟨⟨by linarith [ht.1], by linarith⟩, this⟩) (not_le.2 (by linarith [ht.1]))
  have hcov : ∀ y ∈ range γ, y ∈ f '' Icc (b - 2 * Real.pi) a ∨ y ∈ f '' Icc a b := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := hsurj (b - 2 * Real.pi) y hy
    rcases le_total t a with h | h
    · exact Or.inl ⟨t, ⟨ht.1, h⟩, rfl⟩
    · exact Or.inr ⟨t, ⟨h, by linarith [ht.2]⟩, rfl⟩
  have hboth : ∀ y ∈ U, y ∈ f '' Icc (b - 2 * Real.pi) a → y ∉ f '' Icc a b := by
    rintro _ hyU ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, h⟩
    rcases eq_or_ne s₁ (b - 2 * Real.pi) with rfl | hne
    · exact hbT.2 (hfb ▸ hyU)
    · have h1 : b - 2 * Real.pi < s₁ := lt_of_le_of_ne hs₁.1 (Ne.symm hne)
      have h2 : s₁ = s₂ := hfi (a := s₁) (b := b) (by linarith) ⟨le_rfl, by linarith [hs₁.2]⟩
        ⟨by linarith [hs₁.2, hs₂.1], hs₂.2⟩ h.symm
      have h3 : s₁ = a := le_antisymm hs₁.2 (h2 ▸ hs₂.1)
      exact haT.2 (h3 ▸ hyU)
  have h0 : γ (Circle.exp θ) ∈ f '' Ioo (b - 2 * Real.pi) a := ⟨0, ⟨by linarith, ha0⟩, hf0⟩
  have hends : f '' Icc (b - 2 * Real.pi) a = f '' Ioo (b - 2 * Real.pi) a ∪ {f b, f a} := by
    rw [← Ioo_union_both (by linarith : b - 2 * Real.pi ≤ a), image_union, image_pair, hfb]
  have hEeq : connectedComponentIn (range γ ∩ U) (γ (Circle.exp θ)) =
      f '' Ioo (b - 2 * Real.pi) a := by
    refine Subset.antisymm (fun y hy => ?_)
      ((isPreconnected_Ioo.image f hf.continuousOn).subset_connectedComponentIn h0 hin)
    have hsub := isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_connectedComponentIn (x := γ (Circle.exp θ)) (F := range γ ∩ U))
      (f '' Icc (b - 2 * Real.pi) a) (f '' Icc a b) (isCompact_Icc.image hf).isClosed
      (isCompact_Icc.image hf).isClosed (fun z hz => hcov z (hEsub hz).1)
      (eq_empty_iff_forall_notMem.2 fun z hz => hboth z (hEsub hz.1).2 hz.2.1 hz.2.2)
    have h1 : y ∈ f '' Icc (b - 2 * Real.pi) a := by
      rcases hsub with h | h
      · exact h hy
      · exact absurd (h (mem_connectedComponentIn ⟨mem_range_self _, hxU⟩))
          (hboth _ hxU (hends ▸ Or.inl h0))
    rw [hends] at h1
    refine h1.resolve_right ?_
    rintro (rfl | rfl)
    · exact hbT.2 (hEsub hy).2
    · exact haT.2 (hEsub hy).2
  refine ⟨f b, ⟨hfC b, hbT.2⟩, f a, ⟨hfC a, haT.2⟩, ?_, ?_⟩
  · rw [hEeq, ← hends]
    have := IsArc.of_Icc (by linarith : b - 2 * Real.pi < a) hf.continuousOn
      (hfi (a := b - 2 * Real.pi) (b := a) (by linarith))
    rwa [hfb] at this
  · have : range γ \ connectedComponentIn (range γ ∩ U) (γ (Circle.exp θ)) = f '' Icc a b := by
      rw [hEeq]
      refine Subset.antisymm ?_ ?_
      · rintro y ⟨hy, hy'⟩
        rcases hcov y hy with h | h
        · rw [hends] at h
          rcases h.resolve_left hy' with rfl | rfl
          · exact ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩
          · exact ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩
        · exact h
      · intro y hy
        refine ⟨?_, fun hy' => hboth y (hin hy').2 (hends ▸ Or.inl hy') hy⟩
        obtain ⟨t, -, rfl⟩ := hy
        exact hfC t
    rw [this]
    exact (isCompact_Icc.image hf).isClosed

end Jordan
