import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Composite
import Mathlib.Topology.Homotopy.Path

/-!
# The shadows of string links and the trivial string link

The shadow of an arc is a loop in the surface whose homotopy class depends only on the isotopy
class of the string link and turns composition into concatenation. The trivial string link is
the unit of the composition.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.SurfaceStringLink

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {n : ℕ}
  {x : Fin n → S}

/-- The shadow of an arc in the surface, as a loop at its point. -/
def shadowPath (γ : SurfaceStringLink I x) (i : Fin n) : Path (x i) (x i) where
  toFun t := (γ.toProperLink.arc i (t : ℝ)).1
  continuous_toFun := continuous_fst.comp
    ((γ.toProperLink.isProperLinkFamily.arc_smooth i).continuousOn.comp_continuous
      continuous_subtype_val fun t => t.2)
  source' := by simp [γ.arc_zero i]
  target' := by simp [γ.arc_one i]

lemma shadowPath_apply (γ : SurfaceStringLink I x) (i : Fin n) (t : unitInterval) :
    γ.shadowPath i t = (γ.toProperLink.arc i (t : ℝ)).1 := rfl

/-- Isotopic string links have homotopic shadows. -/
theorem IsIsotopic.shadowPath_homotopic {γ γ' : SurfaceStringLink I x} (h : γ.IsIsotopic γ')
    (i : Fin n) : (γ.shadowPath i).Homotopic (γ'.shadowPath i) := by
  obtain ⟨Ψ, hΨ, e⟩ := joined_of_isIsotopic h
  refine ⟨⟨⟨⟨fun q => (Ψ i ((q.1 : ℝ), (q.2 : ℝ))).1, ?_⟩, fun t => ?_, fun t => ?_⟩, ?_⟩⟩
  · exact continuous_fst.comp ((hΨ.smooth i).continuousOn.comp_continuous (by fun_prop)
      fun q => ⟨mem_univ _, q.2.2⟩)
  · simpa [shadowPath_apply, arcs] using congrArg Prod.fst (e i t t.2).1
  · simpa [shadowPath_apply, arcs] using congrArg Prod.fst (e i t t.2).2
  · rintro u t (rfl | rfl)
    · simp [hΨ.start]
    · simp [hΨ.finish]

/-- Composition concatenates shadows. -/
theorem IsComposite.shadowPath_homotopic (hx : ∀ i, I.IsInteriorPoint (x i))
    {γ γ' γ'' : SurfaceStringLink I x} (h : IsComposite γ γ' γ'') (i : Fin n) :
    (γ''.shadowPath i).Homotopic ((γ.shadowPath i).trans (γ'.shadowPath i)) := by
  obtain ⟨g, g', g'', hg, hg', hg'', sg, sg', e⟩ := h
  obtain ⟨G, eG, iG⟩ := exists_stack hx g g' sg sg'
  have hGG : g''.IsIsotopic G := ProperLink.isIsotopic_of_range_eq (fun i => i.elim0) fun i =>
    ⟨(e i).trans (iG i).symm, (g''.arc_zero i).trans (G.arc_zero i).symm,
      (g''.arc_one i).trans (G.arc_one i).symm⟩
  have hG : G.shadowPath i = (g.shadowPath i).trans (g'.shadowPath i) := by
    ext t
    rw [Path.trans_apply, shadowPath_apply,
      show G.toProperLink.arc i (t : ℝ) = _ from eG i t.2, stackArc]
    split_ifs with h2
    · rfl
    · rfl
  refine ((IsIsotopic.shadowPath_homotopic (hg''.trans _ _ _ hGG) i).trans ?_)
  rw [hG]
  exact ((hg.shadowPath_homotopic i).symm.hcomp (hg'.shadowPath_homotopic i).symm)

/-- On distinct interior points there is a trivial string link. -/
theorem exists_isTrivial (hx : ∀ i, I.IsInteriorPoint (x i)) (hxi : Function.Injective x) :
    ∃ γ : SurfaceStringLink I x, γ.IsTrivial := by
  have P : IsProfile I x (fun i _ => x i) fun _ t => t := by
    refine ⟨fun i => contMDiffOn_const, fun i => contDiffOn_id, fun i t _ => hx i, fun i => rfl,
      fun i => rfl, fun i t ht => ht, fun i => rfl, fun i => rfl, fun i => ?_, fun i => ?_,
      fun i _ ht => .inl ?_, fun i j s _ t _ hp hh => ⟨hxi hp, hh⟩⟩ <;>
      rw [derivWithin_id' _ _ (uniqueDiffOn_Icc zero_lt_one _ (by first | exact ht | simp))] <;>
      exact one_ne_zero
  exact ⟨⟨⟨fun i => i.elim0, _, P.isProperLinkFamily _⟩, fun i => by simp [cylinderPoint],
    fun i => by simp [cylinderPoint]⟩, fun i t _ => rfl⟩

/-- A trivial string link is straight near its ends. -/
lemma IsTrivial.isStraightNearEnds {γ : SurfaceStringLink I x} (h : γ.IsTrivial) :
    γ.IsStraightNearEnds := fun i =>
  ⟨eventually_nhdsWithin_of_forall fun _ ht => h i ht,
    eventually_nhdsWithin_of_forall fun _ ht => h i ht⟩

/-- Trivial string links are isotopic. -/
lemma IsTrivial.isIsotopic {γ γ' : SurfaceStringLink I x} (h : γ.IsTrivial) (h' : γ'.IsTrivial) :
    γ.IsIsotopic γ' :=
  isIsotopic_of_joined ⟨_, isLinkFamily_const γ, fun i _ ht =>
    ⟨rfl, (h i ht).trans (h' i ht).symm⟩⟩

/-- A height map of the interval that is the squeeze into the upper half above `δ`. -/
def lift (δ c : ℝ) (h : ℝ) : ℝ :=
  h + c * (1 - h) / 2 * Real.smoothTransition (h / δ)

lemma lift_zero (δ c : ℝ) : lift δ c 0 = 0 := by simp [lift, Real.smoothTransition.zero]

lemma lift_one (δ c : ℝ) : lift δ c 1 = 1 := by simp [lift]

lemma contDiff_lift (δ : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℝ => lift δ q.1 q.2 :=
  contDiff_snd.add (((contDiff_fst.mul (contDiff_const.sub contDiff_snd)).div_const 2).mul
    (Real.smoothTransition.contDiff.comp (contDiff_snd.div_const δ)))

lemma lift_strictMono {δ c : ℝ} (hδ : 0 < δ) (hc : c ∈ Icc (0 : ℝ) 1) {a b : ℝ}
    (hb : b ≤ 1) (hab : a < b) : lift δ c a < lift δ c b := by
  have h1 := Real.smoothTransition.le_one (b / δ)
  have h2 := Real.smoothTransition.nonneg (b / δ)
  have h3 : Real.smoothTransition (a / δ) ≤ Real.smoothTransition (b / δ) :=
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right hab.le hδ.le)
  have h4 : c * Real.smoothTransition (b / δ) ≤ 1 := mul_le_one₀ hc.2 h2 h1
  have h5 : 0 ≤ c * (1 - a) * (Real.smoothTransition (b / δ) - Real.smoothTransition (a / δ)) :=
    mul_nonneg (mul_nonneg hc.1 (by linarith)) (by linarith)
  simp only [lift]
  nlinarith

lemma lift_mem {δ c : ℝ} (hδ : 0 < δ) (hc : c ∈ Icc (0 : ℝ) 1) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    lift δ c a ∈ Ioo (0 : ℝ) 1 := by
  have h1 := lift_strictMono hδ hc ha.2.le ha.1
  have h2 := lift_strictMono hδ hc le_rfl ha.2
  rw [lift_zero] at h1
  rw [lift_one] at h2
  exact ⟨h1, h2⟩

lemma deriv_lift_pos {δ c : ℝ} (hδ : 0 < δ) (hc : c ∈ Icc (0 : ℝ) 1) {a : ℝ} (ha : a ≤ 1) :
    0 < deriv (lift δ c) a := by
  have hd : Differentiable ℝ fun h : ℝ => Real.smoothTransition (h / δ) :=
    (Real.smoothTransition.contDiff (n := 1).comp (contDiff_id.div_const δ)).differentiable
      (by simp)
  have h0 : 0 ≤ deriv (fun h : ℝ => Real.smoothTransition (h / δ)) a :=
    Monotone.deriv_nonneg fun u v huv =>
      Real.smoothTransition.monotone (div_le_div_of_nonneg_right huv hδ.le)
  have he : HasDerivAt (lift δ c) (1 + (c * (-1) / 2 * Real.smoothTransition (a / δ) +
      c * (1 - a) / 2 * deriv (fun h : ℝ => Real.smoothTransition (h / δ)) a)) a :=
    (hasDerivAt_id a).add
      (((((hasDerivAt_id a).const_sub 1).const_mul c).div_const 2).mul (hd a).hasDerivAt)
  rw [he.deriv]
  nlinarith [Real.smoothTransition.le_one (a / δ), Real.smoothTransition.nonneg (a / δ), hc.1,
    hc.2, mul_nonneg (mul_nonneg hc.1 (show 0 ≤ 1 - a by linarith)) h0]

/-- Increasing changes of height move a string link through string links. -/
theorem isLinkFamily_heightChange (hx : ∀ i, I.IsInteriorPoint (x i)) (g : SurfaceStringLink I x)
    {φ : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ ∞ fun q : ℝ × ℝ => φ q.1 q.2)
    (hbot : ∀ c, φ c 0 = 0) (htop : ∀ c, φ c 1 = 1)
    (hpos : ∀ c ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (0 : ℝ) 1, 0 < deriv (φ c) a) :
    IsLinkFamily I x fun i (q : ℝ × ℝ) =>
      cylinderPoint (g.arcs i q.2).1 (φ (Real.smoothTransition q.1) (g.arcs i q.2).2) := by
  have P := isProfile_of_isProperLinkFamily hx g.toProperLink.isProperLinkFamily g.arc_zero
    g.arc_one
  set h : Fin n → ℝ → ℝ := fun i t => ((g.arcs i t).2 : ℝ)
  set p : Fin n → ℝ → S := fun i t => (g.arcs i t).1
  have hdiff : ∀ c, Differentiable ℝ (φ c) := fun c =>
    (hφ.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ ∞ fun a => φ c a).differentiable
      (by simp)
  have hmono : ∀ c ∈ Icc (0 : ℝ) 1, StrictMonoOn (φ c) (Icc 0 1) := fun c hc =>
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) (hdiff c).continuous.continuousOn fun a ha =>
      hpos c hc a (interior_subset ha)
  set w : ℝ → ℝ := Real.smoothTransition
  have hw : ∀ u, w u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have Q : ∀ u, IsProfile I x p fun i t => φ (w u) (h i t) := fun u => by
    have hder : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (fun t => φ (w u) (h i t)) (Icc 0 1) t =
        deriv (φ (w u)) (h i t) * derivWithin (h i) (Icc 0 1) t := fun i t ht =>
      ((hdiff (w u) _).hasDerivAt.comp_hasDerivWithinAt t ((P.height_smooth i).differentiableOn
        (by simp) t ht).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    have hne : ∀ i t, deriv (φ (w u)) (h i t) ≠ 0 := fun i t =>
      (hpos _ (hw u) _ (g.arcs i t).2.2).ne'
    refine ⟨P.shadow_smooth, fun i => (hφ.comp
        (contDiff_const.prodMk contDiff_id)).comp_contDiffOn (P.height_smooth i),
      P.shadow_interior, P.shadow_zero, P.shadow_one, fun i t ht => ?_,
      fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i t ht => ?_,
      fun i j s hs t ht hp hh => P.injective i j s hs t ht hp
        ((hmono _ (hw u)).injOn (g.arcs i s).2.2 (g.arcs j t).2.2 hh)⟩
    · have hm : h i t ∈ Ioo (0 : ℝ) 1 := P.height_mem i t ht
      have l := hmono _ (hw u) (left_mem_Icc.2 zero_le_one) (g.arcs i t).2.2 hm.1
      have r := hmono _ (hw u) (g.arcs i t).2.2 (right_mem_Icc.2 zero_le_one) hm.2
      rw [hbot] at l; rw [htop] at r
      exact ⟨l, r⟩
    · simp [h, arcs, g.arc_zero, hbot]
    · simp [h, arcs, g.arc_one, htop]
    · rw [hder i 0 (by simp)]
      exact mul_ne_zero (hne i 0) (P.height_deriv_zero i)
    · rw [hder i 1 (by simp)]
      exact mul_ne_zero (hne i 1) (P.height_deriv_one i)
    · refine (P.velocity i t ht).imp_left fun hv => ?_
      rw [hder i t ht]
      exact mul_ne_zero (hne i t) hv
  refine ⟨fun i => contMDiffOn_cylinderPoint
      ((contMDiffOn_cylinder_iff.1 ((isLinkFamily_const g).smooth i)).1) ?_ fun q hq =>
        (Q q.1).mapsTo i hq.2,
    fun u => (Q u).isProperLinkFamily _, fun i u => ?_, fun i u => ?_⟩
  · exact hφ.comp_contDiffOn
      ((Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn.prodMk
        (contMDiffOn_cylinder_iff.1 ((isLinkFamily_const g).smooth i)).2)
  · simp [cylinderPoint, arcs, g.arc_zero, hbot]
  · simp [cylinderPoint, arcs, g.arc_one, htop]

/-- Increasing changes of height that start from the identity give an isotopy of a string
link. -/
theorem exists_heightChange (hx : ∀ i, I.IsInteriorPoint (x i)) (g : SurfaceStringLink I x)
    {φ : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ ∞ fun q : ℝ × ℝ => φ q.1 q.2) (h0 : ∀ a, φ 0 a = a)
    (hbot : ∀ c, φ c 0 = 0) (htop : ∀ c, φ c 1 = 1)
    (hpos : ∀ c ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (0 : ℝ) 1, 0 < deriv (φ c) a) :
    ∃ G : SurfaceStringLink I x, g.IsIsotopic G ∧
      ∀ i t, G.toProperLink.arc i t = cylinderPoint (g.arcs i t).1 (φ 1 (g.arcs i t).2) := by
  set Φ : Fin n → ℝ × ℝ → S × unitInterval := fun i q =>
    cylinderPoint (g.arcs i q.2).1 (φ (Real.smoothTransition q.1) (g.arcs i q.2).2)
  have hΦ : IsLinkFamily I x Φ := isLinkFamily_heightChange hx g hφ hbot htop hpos
  refine ⟨⟨⟨fun i => i.elim0, fun i t => Φ i (1, t), hΦ.link 1⟩, fun i => hΦ.start i 1,
    fun i => hΦ.finish i 1⟩, isIsotopic_of_joined ⟨Φ, hΦ, fun i t _ => ⟨?_, rfl⟩⟩, fun i t => ?_⟩
  · simp [Φ, h0, Real.smoothTransition.zero, cylinderPoint_coe]
  · show cylinderPoint _ (φ (Real.smoothTransition 1) _) = _
    rw [Real.smoothTransition.one]

/-- A link straight up to `η` does not come back below some positive height afterwards. -/
theorem exists_bottom_gap (hx : ∀ i, I.IsInteriorPoint (x i)) (g : SurfaceStringLink I x) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ d > (0 : ℝ), d ≤ η ∧ ∀ i, ∀ t ∈ Icc η 1, d ≤ ((g.arcs i t).2 : ℝ) := by
  have P := isProfile_of_isProperLinkFamily hx g.toProperLink.isProperLinkFamily g.arc_zero
    g.arc_one
  have hsep : ∀ i, ∃ δ > (0 : ℝ), δ ≤ η ∧ ∀ t ∈ Icc η 1, δ ≤ ((g.arcs i t).2 : ℝ) := fun i => by
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hη1)
      ((P.height_smooth i).continuousOn.mono (Icc_subset_Icc hη.le le_rfl))
    have hpos : 0 < ((g.arcs i t₀).2 : ℝ) := by
      rcases eq_or_lt_of_le ht₀.2 with rfl | h1
      · simp [arcs, g.arc_one]
      · exact (P.height_mem i t₀ ⟨by linarith [ht₀.1], h1⟩).1
    exact ⟨min η _, lt_min hη hpos, min_le_left _ _, fun t ht =>
      (min_le_right _ _).trans (hmin ht)⟩
  choose δ hδ hδη hδh using hsep
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨η, hη, le_rfl, fun i => (IsEmpty.false i).elim⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min δ
  exact ⟨δ i₀, hδ i₀, hδη i₀, fun i t ht => (hi₀ i).trans (hδh i t ht)⟩

/-- The trivial string link is a left unit of composition. -/
theorem IsTrivial.isComposite_left (hx : ∀ i, I.IsInteriorPoint (x i))
    (hxi : Function.Injective x) {e : SurfaceStringLink I x} (he : e.IsTrivial)
    (γ : SurfaceStringLink I x) : IsComposite e γ γ := by
  obtain ⟨g, hγ, hg⟩ := exists_isStraightNearEnds hx hxi γ
  obtain ⟨η, hη, hη2, hb, -⟩ := exists_straight_of_isStraightNearEnds (γ := g.arcs) hg
  -- above `d` the link has left its straight beginning
  obtain ⟨d, hd, hdη, hdh⟩ := exists_bottom_gap hx g hη (by linarith)
  obtain ⟨G, hgG, hG⟩ := exists_heightChange hx g (φ := lift d) (contDiff_lift d)
    (fun a => by simp [lift]) (lift_zero d) (lift_one d)
    fun c hc a ha => deriv_lift_pos hd hc ha.2
  refine ⟨e, g, G, .refl _, hγ, hγ.trans _ _ _ hgG, he.isStraightNearEnds, hg, fun i => ?_⟩
  -- the arcs of `G` are straight up to the middle and squeezed above
  have hsq : ∀ a : ℝ, d ≤ a → lift d 1 a = (1 + a) / 2 := fun a ha => by
    rw [lift, Real.smoothTransition.one_of_one_le ((one_le_div₀ hd).2 ha)]
    ring
  set h : Fin n → ℝ → ℝ := fun i t => ((g.arcs i t).2 : ℝ)
  set p : Fin n → ℝ → S := fun i t => (g.arcs i t).1
  have hGt : ∀ t, G.toProperLink.arc i t = cylinderPoint (p i t) (lift d 1 (h i t)) := hG i
  have hlow : ∀ t ∈ Icc (0 : ℝ) η, g.toProperLink.arc i t = cylinderPoint (x i) t := hb i
  have hstr : ∀ t ∈ Icc (0 : ℝ) η,
      G.toProperLink.arc i t = cylinderPoint (x i) (lift d 1 t) := fun t ht => by
    rw [hGt]
    simp only [p, h, arcs, hlow t ht, cylinderPoint_fst]
    rw [cylinderPoint_height _ ⟨ht.1, by linarith [ht.2]⟩]
  have hup : ∀ t ∈ Icc η 1, G.toProperLink.arc i t = upperHalf (g.toProperLink.arc i t) :=
    fun t ht => by rw [hGt, upperHalf_eq, hsq _ (hdh i t ht)]; rfl
  ext q
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases le_total t η with hle | hle
    · rcases le_total (lift d 1 t) (1 / 2) with hh | hh
      · refine .inl ⟨_, ⟨2 * lift d 1 t, ⟨?_, by linarith⟩, rfl⟩, ?_⟩
        · rcases eq_or_lt_of_le ht.1 with rfl | h0
          · simp [lift_zero]
          · linarith [(lift_mem hd (c := 1) ⟨zero_le_one, le_rfl⟩ (a := t) ⟨h0, by linarith⟩).1]
        · rw [hstr t ⟨ht.1, hle⟩, show e.toProperLink.arc i _ = _ from he i ⟨?_, by linarith⟩]
          · show lowerHalf (cylinderPoint _ _) = _
            rw [lowerHalf_eq, cylinderPoint_fst, cylinderPoint_height _ ⟨?_, by linarith⟩,
              mul_div_cancel_left₀ _ two_ne_zero]
            rcases eq_or_lt_of_le ht.1 with rfl | h0
            · simp [lift_zero]
            · exact mul_nonneg zero_le_two (lift_mem hd ⟨zero_le_one, le_rfl⟩
                  ⟨h0, by linarith⟩).1.le
          · rcases eq_or_lt_of_le ht.1 with rfl | h0
            · simp [lift_zero]
            · exact mul_nonneg zero_le_two (lift_mem hd ⟨zero_le_one, le_rfl⟩
                  ⟨h0, by linarith⟩).1.le
      · have hle' : lift d 1 t ≤ lift d 1 η := by
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact le_rfl
          · exact (lift_strictMono hd ⟨zero_le_one, le_rfl⟩ (by linarith) hlt).le
        rw [hsq η hdη] at hle'
        refine .inr ⟨_, ⟨2 * lift d 1 t - 1, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
        rw [hstr t ⟨ht.1, hle⟩, hlow _ ⟨by linarith, by linarith⟩, upperHalf_eq, cylinderPoint_fst,
          cylinderPoint_height _ ⟨by linarith, by linarith⟩]
        congr 1; ring
    · exact .inr ⟨_, ⟨t, ht, rfl⟩, (hup t ⟨hle, ht.2⟩).symm⟩
  · -- every point of the stack is reached, by the intermediate value theorem on the straight part
    have hivt : ∀ a ∈ Icc (0 : ℝ) ((1 + η) / 2), ∃ t ∈ Icc (0 : ℝ) η, lift d 1 t = a := fun a ha =>
      intermediate_value_Icc hη.le
        ((contDiff_lift d).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        (by simpa [lift_zero, hsq η hdη] using ha)
    rintro (⟨_, ⟨s, hs, rfl⟩, rfl⟩ | ⟨_, ⟨s, hs, rfl⟩, rfl⟩)
    · obtain ⟨t, ht, hta⟩ := hivt (s / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      refine ⟨t, ⟨ht.1, by linarith [ht.2]⟩, ?_⟩
      rw [hstr t ht, hta, show e.toProperLink.arc i s = _ from he i hs]
      show _ = lowerHalf (cylinderPoint _ _)
      rw [lowerHalf_eq, cylinderPoint_fst, cylinderPoint_height _ hs]
    · rcases le_total s η with hle | hle
      · obtain ⟨t, ht, hta⟩ := hivt ((1 + s) / 2) ⟨by linarith [hs.1], by linarith⟩
        refine ⟨t, ⟨ht.1, by linarith [ht.2]⟩, ?_⟩
        rw [hstr t ht, hta, hlow s ⟨hs.1, hle⟩, upperHalf_eq, cylinderPoint_fst,
          cylinderPoint_height _ hs]
      · exact ⟨s, hs, hup s ⟨hle, hs.2⟩⟩

end Canon.SurfaceStringLink
