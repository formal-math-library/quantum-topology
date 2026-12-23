/-
Locally trivial bundles over an interval are trivial; the fibre of a bundle over the circle is
injective on fundamental groups.
-/
import Canon.Lemmas.Topology.CircleBundle
import Canon.Lemmas.Topology.CircleFibre

/-!
# The fibre of a bundle over the circle

This file contains lemmas only, stated in Mathlib's terms.  Let `p : E → B` be locally trivial:
every point of `B` lies in the base set of a local trivialisation (`Bundle.Trivialization`).

## Bundles over an interval

The pullback of `p` along a curve `c : ℝ → B` is trivial over every interval `[a, b]`: the
interval is cut into pieces that `c` maps into base sets of trivialisations, and the
trivialisations over two adjacent pieces are glued after correcting the second one by the
homeomorphism of the fibre by which they differ at the common end point.

* `Bundle.IsTransport p c a b Φ Ψ`: the maps `Φ : E × ℝ → F` and `Ψ : F × ℝ → E` trivialise the
  pullback of `p` along `c` over `[a, b]`.
* `Bundle.Trivialization.isTransport`, `Bundle.IsTransport.glue`: one trivialisation; gluing.
* `Bundle.exists_isTransport`: a fibre bundle over an interval is trivial.

## Bundles over the circle

For a locally trivial `p : E → Circle`, the long exact sequence of the fibration starts with
`1 → π₁(fibre) → π₁(E) → π₁(S¹)`.

* `Bundle.homotopic_refl_of_map_val_homotopic_refl`, `Bundle.injective_fundamentalGroup_map_val`:
  the inclusion of a fibre is injective on fundamental groups.
* `Bundle.exists_map_ne_one_of_isPreconnected_fiber`: if a fibre is connected, the projection is
  not trivial on fundamental groups.
* `Bundle.subsingleton_fundamentalGroup_fiber`: if moreover the fundamental group of `E` is
  cyclic, the fibre has trivial fundamental group.
-/

open Set Topology Bundle unitInterval

namespace Bundle

variable {E B F : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
  {p : E → B}

/-- The maps `Φ : E × ℝ → F` and `Ψ : F × ℝ → E` trivialise the pullback of `p : E → B` along
the curve `c : ℝ → B` over the interval `[a, b]`: for `t` in `[a, b]` the maps `x ↦ Φ (x, t)`
and `y ↦ Ψ (y, t)` are mutually inverse bijections between the fibre of `p` over `c t` and `F`,
and both depend continuously on the point and on `t`. -/
def IsTransport (p : E → B) (c : ℝ → B) (a b : ℝ) (Φ : E × ℝ → F) (Ψ : F × ℝ → E) : Prop :=
  ContinuousOn Φ {q | q.2 ∈ Icc a b ∧ p q.1 = c q.2} ∧
    ContinuousOn Ψ {q | q.2 ∈ Icc a b} ∧
      ∀ t ∈ Icc a b, (∀ y, p (Ψ (y, t)) = c t) ∧ (∀ y, Φ (Ψ (y, t), t) = y) ∧
        ∀ x, p x = c t → Ψ (Φ (x, t), t) = x

/-- A local trivialisation of `p` whose base set contains the arc `c '' [a, b]` trivialises the
pullback of `p` along `c` over `[a, b]`. -/
theorem Trivialization.isTransport (e : Trivialization F p) {c : ℝ → B} (hc : Continuous c)
    {a b : ℝ} (h : ∀ t ∈ Icc a b, c t ∈ e.baseSet) :
    IsTransport p c a b (fun q => (e q.1).2)
      (fun q => e.toOpenPartialHomeomorph.symm (c q.2, q.1)) := by
  refine ⟨?_, ?_, fun t ht => ⟨fun y => ?_, fun y => ?_, fun x hx => ?_⟩⟩
  · refine continuous_snd.comp_continuousOn
      (e.toOpenPartialHomeomorph.continuousOn.comp continuous_fst.continuousOn fun q hq => ?_)
    exact e.mem_source.2 (hq.2 ▸ h _ hq.1)
  · refine e.toOpenPartialHomeomorph.continuousOn_symm.comp
      ((hc.comp continuous_snd).prodMk continuous_fst).continuousOn fun q hq => ?_
    exact e.mem_target.2 (h _ hq)
  · exact e.proj_symm_apply' (h t ht)
  · change (e (e.toOpenPartialHomeomorph.symm (c t, y))).2 = y
    rw [e.apply_symm_apply' (h t ht)]
  · have hxs : x ∈ e.source := e.mem_source.2 (hx ▸ h t ht)
    change e.toOpenPartialHomeomorph.symm (c t, (e x).2) = x
    rw [← hx]
    exact e.symm_apply_mk_proj hxs

omit [TopologicalSpace B] in
/-- Trivialisations of the pullback of `p` along `c` over two adjacent intervals `[a, s]` and
`[s, b]` are glued to a trivialisation over `[a, b]`: the second one is corrected by the
homeomorphism of `F` by which the two differ over `s`. -/
theorem IsTransport.glue {c : ℝ → B} {a s b : ℝ} {Φ₁ Φ₂ : E × ℝ → F} {Ψ₁ Ψ₂ : F × ℝ → E}
    (h₁ : IsTransport p c a s Φ₁ Ψ₁) (h₂ : IsTransport p c s b Φ₂ Ψ₂) (has : a ≤ s)
    (hsb : s ≤ b) :
    IsTransport p c a b (fun q => if q.2 ≤ s then Φ₁ q else Φ₁ (Ψ₂ (Φ₂ q, s), s))
      (fun q => if q.2 ≤ s then Ψ₁ q else Ψ₂ (Φ₂ (Ψ₁ (q.1, s), s), q.2)) := by
  obtain ⟨hΦ₁, hΨ₁, hi₁⟩ := h₁
  obtain ⟨hΦ₂, hΨ₂, hi₂⟩ := h₂
  have hs₁ : s ∈ Icc a s := ⟨has, le_rfl⟩
  have hs₂ : s ∈ Icc s b := ⟨le_rfl, hsb⟩
  -- the two homeomorphisms of `F` by which the trivialisations differ over `s`
  have hσ : Continuous fun y : F => Φ₁ (Ψ₂ (y, s), s) := by
    have h1 : Continuous fun y : F => Ψ₂ (y, s) :=
      hΨ₂.comp_continuous (by fun_prop) fun y => hs₂
    exact hΦ₁.comp_continuous (h1.prodMk continuous_const) fun y => ⟨hs₁, (hi₂ s hs₂).1 y⟩
  have hτ : Continuous fun y : F => Φ₂ (Ψ₁ (y, s), s) := by
    have h1 : Continuous fun y : F => Ψ₁ (y, s) :=
      hΨ₁.comp_continuous (by fun_prop) fun y => hs₁
    exact hΦ₂.comp_continuous (h1.prodMk continuous_const) fun y => ⟨hs₂, (hi₁ s hs₁).1 y⟩
  have hστ : ∀ y, Φ₁ (Ψ₂ (Φ₂ (Ψ₁ (y, s), s), s), s) = y := fun y => by
    rw [(hi₂ s hs₂).2.2 _ ((hi₁ s hs₁).1 y), (hi₁ s hs₁).2.1]
  have hτσ : ∀ y, Φ₂ (Ψ₁ (Φ₁ (Ψ₂ (y, s), s), s), s) = y := fun y => by
    rw [(hi₁ s hs₁).2.2 _ ((hi₂ s hs₂).1 y), (hi₂ s hs₂).2.1]
  refine ⟨?_, ?_, fun t ht => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_if_le (continuous_snd.comp continuous_subtype_val) continuous_const
      ?_ ?_ ?_
    · exact hΦ₁.comp continuous_subtype_val.continuousOn fun x hx => ⟨⟨x.2.1.1, hx⟩, x.2.2⟩
    · exact hσ.comp_continuousOn
        (hΦ₂.comp continuous_subtype_val.continuousOn fun x hx => ⟨⟨hx, x.2.1.2⟩, x.2.2⟩)
    · rintro ⟨⟨x, t⟩, hx⟩ (hts : t = s)
      subst hts
      change Φ₁ (x, t) = Φ₁ (Ψ₂ (Φ₂ (x, t), t), t)
      rw [(hi₂ t hs₂).2.2 x hx.2]
  · rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_if_le (continuous_snd.comp continuous_subtype_val) continuous_const
      ?_ ?_ ?_
    · exact hΨ₁.comp continuous_subtype_val.continuousOn fun x hx => ⟨x.2.1, hx⟩
    · have h1 : ContinuousOn (fun x : {q : F × ℝ | q.2 ∈ Icc a b} =>
          (Φ₂ (Ψ₁ ((x : F × ℝ).1, s), s), (x : F × ℝ).2)) {x | s ≤ (x : F × ℝ).2} :=
        ((hτ.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)).continuousOn
      exact hΨ₂.comp h1 fun x hx => ⟨hx, x.2.2⟩
    · rintro ⟨⟨y, t⟩, hy⟩ (hts : t = s)
      subst hts
      change Ψ₁ (y, t) = Ψ₂ (Φ₂ (Ψ₁ (y, t), t), t)
      rw [(hi₂ t hs₂).2.2 _ ((hi₁ t hs₁).1 y)]
  · by_cases hts : t ≤ s
    · have ht₁ : t ∈ Icc a s := ⟨ht.1, hts⟩
      simp only [if_pos hts]
      exact hi₁ t ht₁
    · have ht₂ : t ∈ Icc s b := ⟨(not_le.1 hts).le, ht.2⟩
      simp only [if_neg hts]
      refine ⟨fun y => (hi₂ t ht₂).1 _, fun y => ?_, fun x hx => ?_⟩
      · rw [(hi₂ t ht₂).2.1, hστ]
      · rw [hτσ, (hi₂ t ht₂).2.2 x hx]

/-- **A fibre bundle over an interval is trivial.**  If `p : E → B` is locally trivial with
fibre `F`, its pullback along any curve `c : ℝ → B` is trivial over every interval `[a, b]`. -/
theorem exists_isTransport (hp : ∀ x : B, ∃ e : Trivialization F p, x ∈ e.baseSet) {c : ℝ → B}
    (hc : Continuous c) {a b : ℝ} (hab : a ≤ b) :
    ∃ (Φ : E × ℝ → F) (Ψ : F × ℝ → E), IsTransport p c a b Φ Ψ := by
  choose e he using hp
  obtain ⟨t, ht0, htm, ⟨m, hm⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun x : B => {u : Icc a b | c u ∈ (e x).baseSet})
    (fun x => (e x).open_baseSet.preimage (hc.comp continuous_subtype_val))
    (fun u _ => mem_iUnion.2 ⟨c u, he (c u)⟩)
  have key : ∀ n, ∃ (Φ : E × ℝ → F) (Ψ : F × ℝ → E), IsTransport p c a (t n) Φ Ψ := by
    intro n
    induction n with
    | zero =>
      refine ⟨_, _, (e (c a)).isTransport hc fun u hu => ?_⟩
      rw [ht0] at hu
      rw [show u = a from le_antisymm hu.2 hu.1]
      exact he (c a)
    | succ n ih =>
      obtain ⟨Φ₁, Ψ₁, h₁⟩ := ih
      obtain ⟨x, hx⟩ := ht n
      have h₂ : IsTransport p c (t n) (t (n + 1)) _ _ :=
        (e x).isTransport hc fun u hu => by
          have hu' : u ∈ Icc a b := ⟨(t n).2.1.trans hu.1, hu.2.trans (t (n + 1)).2.2⟩
          exact hx (show (⟨u, hu'⟩ : Icc a b) ∈ Icc (t n) (t (n + 1)) from ⟨hu.1, hu.2⟩)
      exact ⟨_, _, h₁.glue h₂ (t n).2.1 (htm n.le_succ)⟩
  obtain ⟨Φ, Ψ, h⟩ := key m
  rw [hm m le_rfl] at h
  exact ⟨Φ, Ψ, h⟩

/-! ### The fibre of a bundle over the circle -/

section Circle

variable {E : Type*} [TopologicalSpace E] {p : E → Circle}

/-- **The fibre of a locally trivial bundle over the circle is injective on fundamental
groups**, at the level of loops: a loop in a fibre which is null-homotopic in the total space is
null-homotopic in the fibre.  The null-homotopy, projected to the circle, lifts to the line; over
an interval of the line the bundle is trivial, and the fibre coordinate of the null-homotopy is a
null-homotopy in the fibre. -/
theorem homotopic_refl_of_map_val_homotopic_refl
    (hp : ∀ z : Circle, ∃ e : Trivialization (p ⁻¹' {z}) p, z ∈ e.baseSet)
    {z : Circle} {x₀ : p ⁻¹' {z}} (γ : Path x₀ x₀)
    (h : (γ.map continuous_subtype_val).Homotopic (Path.refl (x₀ : E))) :
    γ.Homotopic (Path.refl x₀) := by
  obtain ⟨H⟩ := h
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨e, he⟩ := hp (p x)
    exact e.continuousAt_proj (e.mem_source.2 he)
  have hp' : ∀ w : Circle, ∃ e : Trivialization (p ⁻¹' {z}) p, w ∈ e.baseSet := fun w => by
    obtain ⟨e, he⟩ := hp w
    obtain ⟨g⟩ := Trivialization.nonempty_homeomorph_fiber hp w z
    exact ⟨e.transFiberHomeomorph g, he⟩
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, Circle.exp t₀ = z := ⟨_, Circle.exp_arg z⟩
  have hγz : ∀ t, p (γ t : E) = z := fun t => (γ t).2
  -- the null-homotopy, projected to the circle and lifted to the line
  let k : C(I × I, Circle) := ⟨fun q => p (H q), hpc.comp H.continuous⟩
  have hk0 : ∀ a, k (0, a) = Circle.exp ((ContinuousMap.const I t₀) a) := fun a => by
    change p (H (0, a)) = Circle.exp t₀
    rw [H.apply_zero, ht₀]
    exact hγz a
  obtain ⟨l, hl, hl0⟩ : ∃ l : C(I × I, ℝ), (∀ q, Circle.exp (l q) = p (H q)) ∧
      ∀ a, l (0, a) = t₀ :=
    ⟨Circle.isCoveringMap_exp.liftHomotopy k (ContinuousMap.const I t₀) hk0,
      fun q => congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts k _ hk0) q,
      Circle.isCoveringMap_exp.liftHomotopy_zero k _ hk0⟩
  have hls : ∀ (s : I) (t : I), t = 0 ∨ t = 1 → l (s, t) = t₀ := fun s t ht => by
    have h1 := Circle.isCoveringMap_exp.const_of_comp (g := fun s : I => l (s, t))
      (by fun_prop) (fun a a' => by
        rcases ht with rfl | rfl
        · simp only [hl, H.source]
        · simp only [hl, H.target]) s 0
    rw [h1, hl0]
  have hl1 : ∀ t : I, l (1, t) = t₀ := fun t => by
    have h1 := Circle.isCoveringMap_exp.const_of_comp (g := fun t : I => l (1, t))
      (by fun_prop) (fun a a' => by simp only [hl, H.apply_one]; rfl) t 0
    rw [h1, hls 1 0 (Or.inl rfl)]
  -- the bundle is trivial over an interval that contains the values of the lift
  obtain ⟨a, ha⟩ := (isCompact_range l.continuous).bddBelow
  obtain ⟨b, hb⟩ := (isCompact_range l.continuous).bddAbove
  have hmem : ∀ q, l q ∈ Icc a b := fun q => ⟨ha ⟨q, rfl⟩, hb ⟨q, rfl⟩⟩
  have hab : a ≤ b := (hmem (0, 0)).1.trans (hmem (0, 0)).2
  obtain ⟨Φ, Ψ, hΦ, hΨ, hi⟩ := exists_isTransport hp' (c := fun t => Circle.exp t)
    Circle.exp.continuous hab
  have ht₀m : t₀ ∈ Icc a b := hl0 0 ▸ hmem (0, 0)
  have hG : Continuous fun q : I × I => Ψ (Φ (H q, l q), t₀) := by
    have h1 : Continuous fun q : I × I => Φ (H q, l q) :=
      hΦ.comp_continuous (H.continuous.prodMk l.continuous) fun q => ⟨hmem q, (hl q).symm⟩
    exact hΨ.comp_continuous (h1.prodMk continuous_const) fun q => ht₀m
  have hGz : ∀ q, Ψ (Φ (H q, l q), t₀) ∈ p ⁻¹' {z} := fun q => by
    rw [mem_preimage, mem_singleton_iff, (hi t₀ ht₀m).1]
    exact ht₀
  have hback : ∀ x : E, p x = z → Ψ (Φ (x, t₀), t₀) = x := fun x hx =>
    (hi t₀ ht₀m).2.2 x (hx.trans ht₀.symm)
  refine ⟨{ toFun := fun q => ⟨Ψ (Φ (H q, l q), t₀), hGz q⟩
            continuous_toFun := hG.subtype_mk _
            map_zero_left := fun t => ?_
            map_one_left := fun t => ?_
            prop' := fun s t ht => ?_ }⟩
  · apply Subtype.ext
    change Ψ (Φ (H (0, t), l (0, t)), t₀) = (γ t : E)
    rw [H.apply_zero, hl0]
    exact hback _ (hγz t)
  · apply Subtype.ext
    change Ψ (Φ (H (1, t), l (1, t)), t₀) = (x₀ : E)
    rw [H.apply_one, hl1]
    exact hback _ x₀.2
  · apply Subtype.ext
    change Ψ (Φ (H (s, t), l (s, t)), t₀) = (γ t : E)
    rcases ht with rfl | rfl
    · rw [hls s 0 (Or.inl rfl), H.source, γ.source]
      exact hback _ x₀.2
    · rw [hls s 1 (Or.inr rfl), H.target, γ.target]
      exact hback _ x₀.2

/-- **The fibre of a locally trivial bundle over the circle is injective on fundamental
groups**: the inclusion of a fibre into the total space induces an injective homomorphism of
fundamental groups. -/
theorem injective_fundamentalGroup_map_val
    (hp : ∀ z : Circle, ∃ e : Trivialization (p ⁻¹' {z}) p, z ∈ e.baseSet)
    {z : Circle} (x₀ : p ⁻¹' {z}) :
    Function.Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(p ⁻¹' {z}, E)) x₀) := by
  rw [injective_iff_map_eq_one]
  intro α hα
  induction α using Quotient.inductionOn with
  | _ γ =>
    have h1 : (γ.map continuous_subtype_val).Homotopic (Path.refl (x₀ : E)) :=
      Quotient.exact hα
    exact Quotient.sound (homotopic_refl_of_map_val_homotopic_refl hp γ h1)

/-- A locally trivial bundle over the circle with a connected fibre is not trivial on
fundamental groups, when the total space is path-connected and locally path-connected.
Otherwise the projection would lift to the line; but following the circle once around, in a
trivialisation of the bundle along the line, leads from a point of the fibre to a point of the
same fibre at which the lift has increased by `2π`, while the lift is constant on the connected
fibre. -/
theorem exists_map_ne_one_of_isPreconnected_fiber [PathConnectedSpace E]
    [LocallyPathConnectedSpace E] (P : C(E, Circle))
    (hp : ∀ z : Circle, ∃ e : Trivialization (P ⁻¹' {z}) P, z ∈ e.baseSet) (x₀ : E)
    (hconn : IsPreconnected (P ⁻¹' {P x₀})) :
    ∃ α : FundamentalGroup E x₀, FundamentalGroup.map P x₀ α ≠ 1 := by
  by_contra hall
  push Not at hall
  obtain ⟨L, hL⟩ := Circle.exists_lift_of_forall_map_eq_one P x₀ hall
  have hp' : ∀ w : Circle, ∃ e : Trivialization (P ⁻¹' {P x₀}) P, w ∈ e.baseSet := fun w => by
    obtain ⟨e, he⟩ := hp w
    obtain ⟨g⟩ := Trivialization.nonempty_homeomorph_fiber hp w (P x₀)
    exact ⟨e.transFiberHomeomorph g, he⟩
  have hle : L x₀ ≤ L x₀ + 2 * Real.pi := by linarith [Real.pi_pos]
  obtain ⟨Φ, Ψ, -, hΨ, hi⟩ := exists_isTransport hp' (c := fun t => Circle.exp t)
    Circle.exp.continuous hle
  have hl : L x₀ ∈ Icc (L x₀) (L x₀ + 2 * Real.pi) := left_mem_Icc.2 hle
  have hr : L x₀ + 2 * Real.pi ∈ Icc (L x₀) (L x₀ + 2 * Real.pi) := right_mem_Icc.2 hle
  -- the lift of the circle through `x₀`
  have hδ : ContinuousOn (fun t : ℝ => Ψ (Φ (x₀, L x₀), t)) (Icc (L x₀) (L x₀ + 2 * Real.pi)) :=
    hΨ.comp (by fun_prop : Continuous fun t : ℝ => (Φ (x₀, L x₀), t)).continuousOn fun t ht => ht
  have hδ0 : Ψ (Φ (x₀, L x₀), L x₀) = x₀ := (hi _ hl).2.2 x₀ (hL x₀).symm
  have h1 : L (Ψ (Φ (x₀, L x₀), L x₀ + 2 * Real.pi)) = L x₀ + 2 * Real.pi :=
    Circle.isCoveringMap_exp.eqOn_of_comp_eqOn (g₁ := fun t => L (Ψ (Φ (x₀, L x₀), t)))
      (g₂ := id) isPreconnected_Icc (L.continuous.comp_continuousOn hδ) continuousOn_id
      (fun t ht => by
        change Circle.exp (L (Ψ (Φ (x₀, L x₀), t))) = Circle.exp t
        rw [hL]
        exact (hi t ht).1 _) hl (by rw [hδ0]; rfl) hr
  -- the lift is constant on the fibre through `x₀`
  have hx₁ : Ψ (Φ (x₀, L x₀), L x₀ + 2 * Real.pi) ∈ P ⁻¹' {P x₀} := by
    rw [mem_preimage, mem_singleton_iff, (hi _ hr).1, ← hL x₀]
    exact Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
  have h2 : L (Ψ (Φ (x₀, L x₀), L x₀ + 2 * Real.pi)) = L x₀ :=
    Circle.isCoveringMap_exp.eqOn_of_comp_eqOn (g₁ := L) (g₂ := fun _ => L x₀) hconn
      L.continuous.continuousOn continuousOn_const
      (fun x hx => by
        change Circle.exp (L x) = Circle.exp (L x₀)
        rw [hL, hL]
        exact hx) (mem_singleton _) rfl hx₁
  linarith [Real.pi_pos]

/-- **A bundle over the circle with cyclic fundamental group and connected fibre has simply
connected fibres**: if the total space of a locally trivial bundle over the circle is
path-connected and locally path-connected with cyclic fundamental group, then a connected fibre
has trivial fundamental group.  The fundamental group of the fibre injects into that of the
total space, with image in the kernel of the projection, and the projection, being non-trivial
on the cyclic group, is injective there. -/
theorem subsingleton_fundamentalGroup_fiber [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : ∀ z : Circle, ∃ e : Trivialization (p ⁻¹' {z}) p, z ∈ e.baseSet) {z : Circle}
    (x₀ : p ⁻¹' {z}) (hconn : IsPreconnected (p ⁻¹' {z}))
    [IsCyclic (FundamentalGroup E (x₀ : E))] :
    Subsingleton (FundamentalGroup (p ⁻¹' {z}) x₀) := by
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨e, he⟩ := hp (p x)
    exact e.continuousAt_proj (e.mem_source.2 he)
  set P : C(E, Circle) := ⟨p, hpc⟩ with hP
  set ι : C(p ⁻¹' {z}, E) := ⟨Subtype.val, continuous_subtype_val⟩ with hι
  have hx₀ : p x₀ = z := x₀.2
  obtain ⟨α₁, hα₁⟩ := exists_map_ne_one_of_isPreconnected_fiber P hp (x₀ : E)
    (by rw [show P (x₀ : E) = z from hx₀]; exact hconn)
  obtain ⟨g, hg⟩ := exists_zpow_surjective (FundamentalGroup E (x₀ : E))
  have hg1 : FundamentalGroup.map P x₀ g ≠ 1 := fun h => by
    obtain ⟨n, rfl⟩ := hg α₁
    exact hα₁ (by rw [map_zpow, h, one_zpow])
  suffices h : ∀ α : FundamentalGroup (p ⁻¹' {z}) x₀, α = 1 from
    ⟨fun α β => (h α).trans (h β).symm⟩
  intro α
  apply injective_fundamentalGroup_map_val hp x₀
  rw [map_one]
  obtain ⟨n, hn⟩ := hg (FundamentalGroup.map ι x₀ α)
  change g ^ n = _ at hn
  have h1 : FundamentalGroup.map P x₀ (FundamentalGroup.map ι x₀ α) = 1 := by
    have h2 := Circle.map_eq_one_of_forall_eq (P.comp ι) z (fun a => a.2) x₀ α
    induction α using Quotient.inductionOn with
    | _ γ => exact h2
  rw [← hn, map_zpow] at h1
  have hn0 : n = 0 := by
    have h3 := congrArg (fun u => (Circle.fundamentalGroupEquiv _ u).toAdd) h1
    simp only [map_zpow, map_one, toAdd_zpow, toAdd_one, smul_eq_mul, mul_eq_zero] at h3
    rcases h3 with h3 | h3
    · exact h3
    · exact absurd ((Circle.fundamentalGroupEquiv _).injective
        (by rw [map_one]; exact Multiplicative.toAdd.injective h3)) hg1
  rw [← hn, hn0, zpow_zero]

end Circle

end Bundle
