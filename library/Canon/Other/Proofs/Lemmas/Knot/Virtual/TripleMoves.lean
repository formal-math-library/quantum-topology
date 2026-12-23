import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.TripleTimes
import Canon.Other.Proofs.Lemmas.Knot.Virtual.EventWindows
import Canon.Other.Proofs.Lemmas.Knot.Virtual.GaussOrder
import Canon.Other.Proofs.Lemmas.Knot.Virtual.NearbyCrossings
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The Gauss diagrams next to a triple point

Next to a triple point of a moving link the crossings are those followed from outside small
windows round the three branches and the three crossings inside. Diagrams read on one side of
that time are isomorphic, and diagrams read on the two sides differ by a third move.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {hM : Module.finrank ℝ E' = 3} {o : ManifoldOrientation J M} {p : M → F}
  {A : FibreAtlas I J hM o p}

omit [FiniteDimensional ℝ E] [T2Space F] [IsManifold I ∞ F] in
/-- A continuous function on the bundle that separates the points of each fibre puts them in the
order of the height, or in the opposite one. -/
lemma FibreAtlas.exists_height_order (A : FibreAtlas I J hM o p) {b x : F} (hx : x ∈ A.base b)
    {ℓ : M → ℝ} (hℓ : Continuous ℓ) (hℓinj : ∀ y y', p y = p y' → ℓ y = ℓ y' → y = y') :
    ∃ e : ℝ, e ≠ 0 ∧ ∀ y y', p y = x → p y' = x → ℓ y' < ℓ y →
      0 < e * (A.height b y - A.height b y') := by
  have hg : ContinuousOn (fun u => ℓ (A.point b x u)) (Ioo (-1 : ℝ) 1) := fun u hu =>
    (hℓ.continuousAt.comp (A.contMDiffAt_fibre hx hu).continuousAt).continuousWithinAt
  have hgi : InjOn (fun u => ℓ (A.point b x u)) (Ioo (-1 : ℝ) 1) := fun u hu w hw huw => by
    rw [← A.height_point b x hx u hu, ← A.height_point b x hx w hw,
      hℓinj _ _ ((A.proj_point b x hx u hu).trans (A.proj_point b x hx w hw).symm) huw]
  have hy : ∀ y, p y = x → A.height b y ∈ Ioo (-1 : ℝ) 1 ∧
      ℓ (A.point b x (A.height b y)) = ℓ y := fun y hy =>
    ⟨A.height_mem b y (hy ▸ hx), by rw [← hy, A.point_height b y (hy ▸ hx)]⟩
  rcases hg.strictMonoOn_of_injOn_Ioo (by norm_num) hgi with hm | hm
  · refine ⟨1, one_ne_zero, fun y y' hyx hyx' hlt => ?_⟩
    rw [one_mul, sub_pos, ← hm.lt_iff_lt (hy y' hyx').1 (hy y hyx).1]
    simpa only [(hy y' hyx').2, (hy y hyx).2] using hlt
  · refine ⟨-1, by norm_num, fun y y' hyx hyx' hlt => ?_⟩
    rw [neg_one_mul, neg_pos, sub_neg, ← hm.lt_iff_gt (hy y' hyx').1 (hy y hyx).1]
    simpa only [(hy y' hyx').2, (hy y hyx).2] using hlt

namespace SurfaceFamily

variable {G : SurfaceFamily A} {τ₀ : ℝ} {a : Fin 3 → Fin G.numComponents × ℝ}

/-- Round the branches of a triple point there are periodic open windows of small radius outside
which the projection is in general position and which hold both branches of each meeting that
reaches their closure. -/
theorem IsTripleAt.exists_periodicWindows (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1)
    (h : G.IsTripleAt τ₀ (a 0) (a 1) (a 2)) {b : F} (hb : b = G.shadow (a 0).1 (τ₀, (a 0).2)) :
    ∃ (ε : ℝ) (W : Fin G.numComponents → Set ℝ), 0 < ε ∧ ε ≤ 1 / 4 ∧
      (∀ i, IsOpen (W i)) ∧ (∀ i, ∀ t ∈ W i, ∀ k : ℤ, t + k ∈ W i) ∧
      G.IsGenericOn τ₀ {u | u.2 ∉ W u.1} ∧
      (∀ u v, G.IsMeeting τ₀ u v → u.2 ∈ closure (W u.1) → u.2 ∈ W u.1 ∧ v.2 ∈ W v.1) ∧
      (∀ l m, ∀ u ∈ Icc ((a l).2 - ε) ((a l).2 + ε), ∀ v ∈ Icc ((a m).2 - ε) ((a m).2 + ε),
        G.shadow (a l).1 (τ₀, u) ∈ A.base b ∧
          (G.plane b (a l).1 (τ₀, u) = G.plane b (a m).1 (τ₀, v) →
            l = m ∧ u = v ∨ u = (a l).2 ∧ v = (a m).2)) ∧
      (∀ l, ∀ u ∈ Icc ((a l).2 - ε) ((a l).2 + ε), ∀ k : ℤ, u + k ∈ closure (W (a l).1)) ∧
      ∀ i, ∀ t ∈ W i, ∃ l, ∃ k : ℤ, (a l).1 = i ∧
        t + k ∈ Ioo ((a l).2 - ε) ((a l).2 + ε) := by
  obtain ⟨δ, hδ, hwin⟩ := h.exists_windows hτ₀ hb
  have hsh : ∀ l, G.shadow (a l).1 (τ₀, (a l).2) = b := fun l =>
    hb ▸ (h.shadow_eq_iff (a l)).2 ⟨l, rfl, 0, by simp⟩
  -- close to a branch only the branch itself meets
  have hev : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ l j, ∀ v ∈ Icc (0 : ℝ) 1,
      G.IsMeeting τ₀ ((a l).1, (a l).2 + d) (j, v) → d = 0 := by
    refine eventually_all.2 fun l => eventually_all.2 fun j =>
      isCompact_Icc.eventually_forall_of_forall_eventually fun v _ => ?_
    by_cases hv : G.shadow j (τ₀, v) = b
    swap
    · have c₁ : Continuous fun z : ℝ × ℝ => G.shadow (a l).1 (τ₀, (a l).2 + z.1) :=
        (G.contMDiff_shadow _).continuous.comp (by fun_prop)
      have c₂ : Continuous fun z : ℝ × ℝ => G.shadow j (τ₀, z.2) :=
        (G.contMDiff_shadow _).continuous.comp (by fun_prop)
      filter_upwards [(isOpen_ne_fun c₁ c₂).mem_nhds
        (show G.shadow (a l).1 (τ₀, (a l).2 + 0) ≠ G.shadow j (τ₀, v) by
          rw [add_zero, hsh]; exact Ne.symm hv)] with z hz hm
      exact absurd hm.1 hz
    obtain ⟨m, hjm, k, hk⟩ := (h.shadow_eq_iff (j, v)).1 (hv.trans hb)
    simp only at hjm hk
    have hc : Tendsto (fun z : ℝ × ℝ => ((a l).2 + z.1, z.2 - (k : ℝ))) (𝓝 (0, v))
        (𝓝 ((a l).2, (a m).2)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp [hk])
    filter_upwards [hc.eventually (prod_mem_nhds
      (Icc_mem_nhds (sub_lt_self _ hδ) (lt_add_of_pos_right _ hδ))
      (Icc_mem_nhds (sub_lt_self _ hδ) (lt_add_of_pos_right _ hδ)))] with z hz hm
    have hse : G.shadow (a l).1 (τ₀, (a l).2 + z.1) =
        G.shadow (a m).1 (τ₀, z.2 - (k : ℝ)) := by
      rw [← G.shadow_add_int (a m).1 τ₀ (z.2 - (k : ℝ)) k, sub_add_cancel, hjm]
      exact hm.1
    rcases (hwin l m _ hz.1 _ hz.2).2 (congrArg (surfaceCoord I A.model b) hse) with e | e
    · obtain ⟨rfl, e⟩ := e
      exact absurd (show SameParam ((a l).1, (a l).2 + z.1) (j, z.2) from
        ⟨hjm, k, by dsimp only at e ⊢; linarith⟩) hm.2
    · linarith [e.1]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hq : (0 : ℝ) < min (r / 4) (min δ (1 / 4)) :=
    lt_min (by linarith) (lt_min hδ (by norm_num))
  set ε := min (r / 4) (min δ (1 / 4))
  have hεr : ε ≤ r / 4 := min_le_left _ _
  have hεδ : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  let W : Fin G.numComponents → Set ℝ := fun i =>
    ⋃ l, periodicWindow (a l).1 ((a l).2 - ε) ((a l).2 + ε) i
  have hWmem : ∀ l u, SameParam (a l) u → u.2 ∈ W u.1 := fun l u ⟨h₁, k, hk⟩ => by
    refine mem_iUnion.2 ⟨l, h₁.symm, -k, ?_⟩
    rw [hk, Int.cast_neg, add_neg_cancel_right]
    constructor <;> linarith
  refine ⟨ε, W, hq, (min_le_right _ _).trans (min_le_right _ _),
    fun i => isOpen_iUnion fun l => isOpen_periodicWindow _ _ _ _, fun i t ht k => ?_,
    ⟨fun u _ => h.immersed u, fun u _ v _ => h.transverse u v,
      fun u hu v _ w _ huv huw => by_contra fun hne => ?_⟩, fun u v hm hu => ?_,
    fun l m u hu v hv => hwin l m u ⟨by linarith [hu.1], by linarith [hu.2]⟩ v
      ⟨by linarith [hv.1], by linarith [hv.2]⟩, fun l u hu k => ?_, fun i t ht => ?_⟩
  · obtain ⟨l, hl⟩ := mem_iUnion.1 ht
    exact mem_iUnion.2 ⟨l, add_int_mem_periodicWindow hl k⟩
  · rcases h.sameParam u v w huv huw hne with e | e | e
    exacts [hu (hWmem 0 u e), hu (hWmem 1 u e), hu (hWmem 2 u e)]
  · obtain ⟨l, hl⟩ := mem_iUnion.1 ((closure_iUnion_of_finite
      (f := fun l => periodicWindow (a l).1 ((a l).2 - ε) ((a l).2 + ε) u.1)).subset hu)
    obtain ⟨hi, k, hk⟩ := mem_periodicWindow_of_mem_closure (l' := (a l).2 - 2 * ε)
      (r' := (a l).2 + 2 * ε) (by linarith) (by linarith) hl
    have hs : SameParam u ((a l).1, (a l).2 + (u.2 + k - (a l).2)) := ⟨hi, k, by ring⟩
    have hd := hball (show dist (u.2 + k - (a l).2) 0 < r by
      rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hk.1, hk.2]) l v.1 (Int.fract v.2)
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      (hm.congr hs ⟨rfl, -⌊v.2⌋, by simp [Int.fract, sub_eq_add_neg]⟩)
    rw [hd, add_zero] at hs
    refine ⟨hWmem l u hs.symm, ?_⟩
    obtain ⟨m, hm'⟩ := (h.shadow_eq_iff v).1 (by
      rw [← hm.1, shadow_eq_of_sameParam hs.symm τ₀, ← hb]
      exact hsh l)
    exact hWmem m v hm'
  · rw [← closure_Ioo (by linarith : (a l).2 - ε ≠ (a l).2 + ε)] at hu
    refine map_mem_closure (f := fun t : ℝ => t + (k : ℝ)) (by fun_prop) hu fun t ht => ?_
    exact mem_iUnion.2 ⟨l, rfl, -k, by simpa using ht⟩
  · obtain ⟨l, hl, k, hk⟩ := mem_iUnion.1 ht
    exact ⟨l, k, hl.symm, hk⟩

/-- Next to a triple point diagrams read from the crossings are isomorphic on one side of its
time and differ by a third move across it. The function `ℓ`, which tells apart the points over
one point of the surface, says which branch is higher. -/
theorem IsTripleAt.exists_thirdMove {ℓ : M → ℝ} (hℓ : Continuous ℓ)
    (hℓinj : ∀ y y', p y = p y' → ℓ y = ℓ y' → y = y') (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1)
    (h : G.IsTripleAt τ₀ (a 0) (a 1) (a 2)) :
    ∃ (C : Type) (_ : Fintype C) (Q : ℝ → C × Bool → Fin G.numComponents × ℝ) (s : C → Bool),
      (∀ᶠ τ in 𝓝 τ₀, τ ≠ τ₀ →
        (∀ c, G.IsMeeting τ (Q τ (c, true)) (Q τ (c, false))) ∧
        (∀ c, ℓ (G.curve (Q τ (c, false)).1 (τ, (Q τ (c, false)).2)) <
          ℓ (G.curve (Q τ (c, true)).1 (τ, (Q τ (c, true)).2))) ∧
        (∀ c, s c = true ↔ G.IsMarkedAt τ (Q τ (c, true)) (Q τ (c, false))) ∧
        (∀ x y, SameParam (Q τ x) (Q τ y) → x = y) ∧
        ∀ u v, G.IsMeeting τ u v →
          ∃ c β, SameParam (Q τ (c, β)) u ∧ SameParam (Q τ (c, !β)) v) ∧
      ∃ V ∈ 𝓝 τ₀, ∀ τ ∈ V, ∀ τ' ∈ V, τ ≠ τ₀ → τ' ≠ τ₀ → ∀ D D' : GaussDiagram,
        D.IsReadFrom (Q τ) s → D'.IsReadFrom (Q τ') s → D.IsIso D' ∨ D.IsThirdMove D' := by
  classical
  set b := G.shadow (a 0).1 (τ₀, (a 0).2) with hb
  have hsh : ∀ l, G.shadow (a l).1 (τ₀, (a l).2) = b := fun l =>
    (h.shadow_eq_iff (a l)).2 ⟨l, rfl, 0, by simp⟩
  have hbase : ∀ l, G.shadow (a l).1 (τ₀, (a l).2) ∈ A.base b := fun l =>
    (hsh l).symm ▸ A.mem_base b
  obtain ⟨ε, W, hε, hε4, hWo, hWper, hgen, hin, hwin, hWcl, hWdec⟩ :=
    h.exists_periodicWindows hτ₀ hb
  obtain ⟨C, hC, P, sC, hPcomp, hPc, hP⟩ :=
    exists_nearby_crossings hℓ hℓinj hτ₀ W hWo hWper hgen hin
  obtain ⟨σ, k, hk, hrel, hσ, hσev⟩ := h.exists_arcCrossings hτ₀ hb
    (K := fun l => Icc ((a l).2 - ε) ((a l).2 + ε)) (fun l => isCompact_Icc)
    (fun l => by rw [interior_Icc]; constructor <;> linarith)
    (fun l u hu => (hwin l l u hu u hu).1) fun l m u hu v hv => (hwin l m u hu v hv).2
  -- `r` numbers the branches from the highest down
  let g : Fin 3 → ℝ := fun l => -ℓ (G.curve (a l).1 (τ₀, (a l).2))
  have hg : Injective g := fun l m hlm => by_contra fun hne => by
    have hm := h.isMeeting hne
    exact hm.2 (G.injective τ₀ hτ₀ _ _ _ _ (hℓinj _ _ hm.1 (neg_inj.1 hlm)))
  let r := Tuple.sort g
  have hr : StrictMono (g ∘ r) :=
    (Tuple.monotone_sort g).strictMono_of_injective (hg.comp r.injective)
  -- the crossing `j` of the branches `hi j` and `lo j`, the first one higher
  let hi : Fin 3 → Fin 3 := ![0, 0, 1]
  let lo : Fin 3 → Fin 3 := ![1, 2, 2]
  let br : Fin 3 → Bool → Fin 3 := fun j β => if β then hi j else lo j
  have hhilo : ∀ j, r (hi j) ≠ r (lo j) := fun j =>
    r.injective.ne ((by decide : ∀ j : Fin 3, (![0, 0, 1] : Fin 3 → Fin 3) j ≠ ![1, 2, 2] j) j)
  have hbr : ∀ j β, r (br j β) ≠ r (br j !β) := fun j β => by
    cases β
    exacts [(hhilo j).symm, hhilo j]
  let Q : ℝ → (C ⊕ Fin 3) × Bool → Fin G.numComponents × ℝ := fun τ x =>
    match x with
    | (.inl c, β) => P τ (c, β)
    | (.inr j, β) => ((a (r (br j β))).1, σ τ (r (br j β)) (r (br j !β)))
  have hQ₀ : ∀ j β, Q τ₀ (.inr j, β) = a (r (br j β)) := fun j β => Prod.ext rfl (hσ _ _).1
  have hQc : ∀ x, ContinuousAt (fun τ => (Q τ x).2) τ₀ := by
    rintro ⟨c | j, β⟩
    exacts [hPc (c, β), (hσ _ _).2]
  have hQcomp : ∀ τ x, (Q τ x).1 = (Q τ₀ x).1 := by
    rintro τ ⟨c | j, β⟩
    exacts [hPcomp τ (c, β), rfl]
  have hlt₀ : ∀ j, ℓ (G.curve (Q τ₀ (.inr j, false)).1 (τ₀, (Q τ₀ (.inr j, false)).2)) <
      ℓ (G.curve (Q τ₀ (.inr j, true)).1 (τ₀, (Q τ₀ (.inr j, true)).2)) := fun j => by
    have := hr ((by decide : ∀ j : Fin 3, (![0, 0, 1] : Fin 3 → Fin 3) j < ![1, 2, 2] j) j)
    rw [hQ₀, hQ₀]
    exact neg_lt_neg_iff.1 this
  let s : C ⊕ Fin 3 → Bool := Sum.elim sC fun j =>
    decide (G.IsMarkedAt τ₀ (a (r (hi j))) (a (r (lo j))))
  -- the triangle, and the branch on which two of its visits are twins
  let c₁ : C ⊕ Fin 3 := .inr 0
  let c₂ : C ⊕ Fin 3 := .inr 1
  let c₃ : C ⊕ Fin 3 := .inr 2
  have h₁₂ : c₁ ≠ c₂ := by simp [c₁, c₂]
  have h₂₃ : c₂ ≠ c₃ := by simp [c₂, c₃]
  have h₁₃ : c₁ ≠ c₃ := by simp [c₁, c₃]
  obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇⟩ := LinkDiagram.triangleVisits_apply h₁₂ h₂₃ h₁₃
  set T := LinkDiagram.triangleVisits c₁ c₂ c₃
  have htwin : ∀ j β, ∃ j' β', T (.inr j, β) = (.inr j', β') ∧ br j' β' = br j β ∧
      br j' (!β') ≠ br j !β := fun j β => by
    fin_cases j <;> cases β
    exacts [⟨2, true, q₃, by decide⟩, ⟨1, true, q₁, by decide⟩, ⟨2, false, q₅, by decide⟩,
      ⟨0, true, q₂, by decide⟩, ⟨1, false, q₆, by decide⟩, ⟨0, false, q₄, by decide⟩]
  have hTl : ∀ c β, T (.inl c, β) = (.inl c, β) := fun c β =>
    q₇ _ (by simp [c₁]) (by simp [c₂]) (by simp [c₃])
  have hT₀ : ∀ x, Q τ₀ (T x) = Q τ₀ x := by
    rintro ⟨c | j, β⟩
    · rw [hTl]
    · obtain ⟨j', β', hT, hbr', -⟩ := htwin j β
      rw [hT, hQ₀, hQ₀, hbr']
  -- at the time itself only twins coincide
  obtain ⟨hPm, -, -, hPinj, -, hPout, -⟩ := hP.self_of_nhds
  have hmemW : ∀ l u, SameParam (a l) u → u.2 ∈ closure (W u.1) := fun l u ⟨h₁, k, hk⟩ => by
    rw [← h₁, hk]
    exact hWcl l _ ⟨by linarith, by linarith⟩ k
  have hcoin : ∀ x y, SameParam (Q τ₀ x) (Q τ₀ y) → x ≠ y → y = T x ∧ Q τ₀ x = Q τ₀ y := by
    rintro ⟨c | j, β⟩ ⟨c' | j', β'⟩ hs hne
    · exact absurd (by simpa using hPinj (c, β) (c', β') hs) (by simpa using hne)
    · rw [hQ₀] at hs
      exact absurd (hmemW _ _ hs.symm) (hPout (c, β))
    · rw [hQ₀] at hs
      exact absurd (hmemW _ _ hs) (hPout (c', β'))
    · rw [hQ₀, hQ₀] at hs
      have hb' : br j' β' = br j β := by_contra fun hne' =>
        (h.isMeeting (r.injective.ne hne')).2 hs.symm
      obtain ⟨j'', β'', hT, hbr', hot⟩ := htwin j β
      refine ⟨?_, by rw [hQ₀, hQ₀, hb']⟩
      have huniq : ∀ (i i' : Fin 3) (γ γ' : Bool), br i γ = br i' γ' → br i (!γ) = br i' (!γ') →
          (i, γ) = (i', γ') := by decide
      have hthree : ∀ x y z w : Fin 3, y ≠ x → z ≠ x → w ≠ x → w ≠ y → z = y ∨ z = w := by decide
      rw [hT]
      rcases hthree (br j β) (br j !β) (br j' !β') (br j'' !β'')
        (fun e => hbr j β (congrArg r e.symm))
        (fun e => hbr j' β' (congrArg r (hb'.trans e.symm)))
        (fun e => hbr j'' β'' (congrArg r (hbr'.trans e.symm))) hot with e | e
      · exact absurd (by simpa using (huniq _ _ _ _ hb' e).symm) hne
      · simpa using huniq _ _ _ _ (hb'.trans hbr'.symm) e
  -- how two visits compare at nearby times
  have hfloor : ∀ᶠ τ in 𝓝 τ₀, ∀ x y, (Q τ₀ x).1 = (Q τ₀ y).1 → x ≠ y →
      (¬SameParam (Q τ₀ x) (Q τ₀ y) → ⌊(Q τ y).2 - (Q τ x).2⌋ = ⌊(Q τ₀ y).2 - (Q τ₀ x).2⌋ ∧
        ∀ k : ℤ, (Q τ y).2 ≠ (Q τ x).2 + k) ∧
      |(Q τ y).2 - (Q τ x).2 - ((Q τ₀ y).2 - (Q τ₀ x).2)| < 1 := by
    refine eventually_all.2 fun x => eventually_all.2 fun y => ?_
    set d := (Q τ₀ y).2 - (Q τ₀ x).2
    have hc : Tendsto (fun τ => (Q τ y).2 - (Q τ x).2) (𝓝 τ₀) (𝓝 d) :=
      ((hQc y).sub (hQc x)).tendsto
    by_cases hs : SameParam (Q τ₀ x) (Q τ₀ y)
    · filter_upwards [hc.eventually (Metric.ball_mem_nhds d one_pos)] with τ hτ _ _
      exact ⟨fun h' => absurd hs h', by rwa [← Real.dist_eq]⟩
    by_cases hcomp : (Q τ₀ x).1 = (Q τ₀ y).1
    swap
    · exact .of_forall fun τ h' => absurd h' hcomp
    have hd : (⌊d⌋ : ℝ) < d := (Int.floor_le d).lt_of_ne fun he =>
      hs ⟨hcomp, ⌊d⌋, by simp only [d] at he ⊢; linarith⟩
    filter_upwards [hc.eventually (Metric.ball_mem_nhds d one_pos),
      hc.eventually (Ioo_mem_nhds hd (Int.lt_floor_add_one d))] with τ hτ' hτ _ _
    refine ⟨fun _ => ⟨Int.floor_eq_iff.2 ⟨hτ.1.le, hτ.2⟩, fun k hk => ?_⟩,
      by rwa [← Real.dist_eq]⟩
    have h₁ : (⌊d⌋ : ℝ) < (k : ℝ) := by linarith [hτ.1]
    have h₂ : (k : ℝ) < ((⌊d⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith [hτ.2]
    rw [Int.cast_lt] at h₁ h₂
    omega
  have hmark : ∀ᶠ τ in 𝓝 τ₀, ∀ j, G.IsMeeting τ (Q τ (.inr j, true)) (Q τ (.inr j, false)) →
      (G.IsMarkedAt τ (Q τ (.inr j, true)) (Q τ (.inr j, false)) ↔
        G.IsMarkedAt τ₀ (a (r (hi j))) (a (r (lo j)))) := eventually_all.2 fun j =>
    eventually_isMarkedAt_iff hτ₀ (h.isMeeting (hhilo j))
      (h.transverse _ _ (h.isMeeting (hhilo j))) (hσ _ _).2 (hσ _ _).2 (hσ _ _).1 (hσ _ _).1
  have horder : ∀ᶠ τ in 𝓝 τ₀, ∀ j,
      ℓ (G.curve (Q τ (.inr j, false)).1 (τ, (Q τ (.inr j, false)).2)) <
        ℓ (G.curve (Q τ (.inr j, true)).1 (τ, (Q τ (.inr j, true)).2)) := by
    refine eventually_all.2 fun j => ?_
    have hc : ∀ x, ContinuousAt (fun τ => ℓ (G.curve (Q τ₀ x).1 (τ, (Q τ x).2))) τ₀ := fun x =>
      hℓ.continuousAt.comp (f := fun τ => G.curve (Q τ₀ x).1 (τ, (Q τ x).2))
        ((G.contMDiff _).continuous.continuousAt.comp (f := fun τ => (τ, (Q τ x).2))
          (continuousAt_id.prodMk (hQc x)))
    exact (hc (.inr j, false)).eventually_lt (hc (.inr j, true)) (hlt₀ j)
  have hinbase : ∀ᶠ τ in 𝓝 τ₀, ∀ l, ∀ u ∈ Icc ((a l).2 - ε) ((a l).2 + ε),
      G.shadow (a l).1 (τ, u) ∈ A.base b :=
    eventually_all.2 fun l => isCompact_Icc.eventually_forall_of_forall_eventually fun u hu =>
      G.eventually_mem_base (hwin l l u hu u hu).1
  obtain ⟨V, hV, hVall⟩ := eventually_iff_exists_mem.1
    (hP.and (hσev.and (hfloor.and (hmark.and (horder.and hinbase)))))
  -- twins: their difference has the sign of the speed
  have htwinK : ∀ τ ∈ V, τ ≠ τ₀ → ∀ j β, ∀ j' β', T (.inr j, β) = (.inr j', β') →
      0 < k (r (br j β)) (r (br j' !β')) (r (br j !β)) * (τ - τ₀) *
        ((Q τ (.inr j', β')).2 - (Q τ (.inr j, β)).2) ∧
      |(Q τ (.inr j', β')).2 - (Q τ (.inr j, β)).2| < 1 := fun τ hτ hne j β j' β' hT => by
    obtain ⟨j'', β'', hT', hbr', hot⟩ := htwin j β
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hT'.symm.trans hT)
    simp only [Sum.inr.injEq] at e₁ e₂
    subst e₁ e₂
    obtain ⟨-, ⟨-, -, -, hflip⟩, hfl, -⟩ := hVall τ hτ
    refine ⟨?_, ?_⟩
    · show 0 < _ * _ * (σ τ (r (br j'' β'')) (r (br j'' !β'')) - σ τ (r (br j β)) (r (br j !β)))
      have h₁ := hbr j'' β''
      rw [hbr'] at h₁ ⊢
      exact hflip hne _ _ _ h₁ (hbr j β) (r.injective.ne hot)
    · have := (hfl (.inr j, β) (.inr j'', β'') (by rw [hQ₀, hQ₀, hbr'])
        fun e => hot (by simp only [Prod.mk.injEq, Sum.inr.injEq] at e; rw [e.1, e.2])).2
      simpa [hQ₀, hbr'] using this
  have hTne : ∀ j β, T (.inr j, β) ≠ (.inr j, β) := fun j β e => by
    obtain ⟨j', β', hT, -, hot⟩ := htwin j β
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hT.symm.trans e)
    simp only [Sum.inr.injEq] at e₁ e₂
    exact hot (by rw [e₁, e₂])
  -- two visits are twins or keep their whole difference
  have hpairs : ∀ x y, (Q τ₀ x).1 = (Q τ₀ y).1 → x ≠ y →
      ¬SameParam (Q τ₀ x) (Q τ₀ y) ∨
        ∃ j β j' β', x = (.inr j, β) ∧ y = (.inr j', β') ∧ T (.inr j, β) = (.inr j', β') := by
    intro x y hxy hne
    by_cases hs : SameParam (Q τ₀ x) (Q τ₀ y)
    swap
    · exact .inl hs
    obtain ⟨rfl, -⟩ := hcoin x y hs hne
    obtain ⟨c | j, β⟩ := x
    · exact absurd (hTl c β).symm hne
    · obtain ⟨j', β', hT, -⟩ := htwin j β
      exact .inr ⟨j, β, j', β', rfl, hT, hT⟩
  have hinj : ∀ τ ∈ V, τ ≠ τ₀ → ∀ x y, SameParam (Q τ x) (Q τ y) → x = y := fun τ hτ hne x y hs =>
    by_contra fun hxy => by
    obtain ⟨h₁, m, hm⟩ := hs
    rw [hQcomp τ x, hQcomp τ y] at h₁
    rcases hpairs x y h₁ hxy with hn | ⟨j, β, j', β', rfl, rfl, hT⟩
    · exact ((((hVall τ hτ).2.2.1 x y h₁ hxy).1 hn).2 m) hm
    · obtain ⟨hpos, habs⟩ := htwinK τ hτ hne j β j' β' hT
      rw [hm, add_sub_cancel_left, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt,
        Int.abs_lt_one_iff] at habs
      simp [hm, habs] at hpos
  have hmeet : ∀ τ ∈ V, τ ≠ τ₀ → ∀ c, G.IsMeeting τ (Q τ (c, true)) (Q τ (c, false)) := by
    intro τ hτ hne c
    obtain ⟨⟨hm, -⟩, ⟨hc, -⟩, -, -, -, hbs⟩ := hVall τ hτ
    refine ⟨?_, fun hs => by simpa using hinj τ hτ hne _ _ hs⟩
    rcases c with c | j
    · exact (hm c).1
    · obtain ⟨hu, he⟩ := hc _ _ (hhilo j)
      exact (G.plane_eq_iff (hbs _ _ (interior_subset hu))
        (hbs _ _ (interior_subset (hc _ _ (hhilo j).symm).1))).1 he
  refine ⟨C ⊕ Fin 3, inferInstance, Q, s, ?_, V, hV, ?_⟩
  · filter_upwards [hV] with τ hτ hne
    obtain ⟨⟨-, hPo, hPs, -, -, -, hPcov⟩, ⟨hc, -, honly, -⟩, -, hmk, hord, -⟩ := hVall τ hτ
    refine ⟨hmeet τ hτ hne, fun c => ?_, fun c => ?_, hinj τ hτ hne, fun u v hm => ?_⟩
    · rcases c with c | j
      exacts [hPo c, hord j]
    · rcases c with c | j
      · exact hPs c
      · exact decide_eq_true_iff.trans (hmk j (hmeet τ hτ hne (.inr j))).symm
    rcases hPcov u v hm with ⟨c, β, h₁, h₂⟩ | ⟨hu, hv⟩
    · exact ⟨.inl c, β, h₁, h₂⟩
    obtain ⟨l, ku, hl, hlu⟩ := hWdec _ _ hu
    obtain ⟨m, kv, hm', hmv⟩ := hWdec _ _ hv
    have su : SameParam ((a l).1, u.2 + ku) u := ⟨hl, -ku, by simp⟩
    have sv : SameParam ((a m).1, v.2 + kv) v := ⟨hm', -kv, by simp⟩
    have hme := hm.congr su.symm sv.symm
    rcases honly l m _ (Ioo_subset_Icc_self hlu) _ (Ioo_subset_Icc_self hmv)
      (congrArg (surfaceCoord I A.model b) hme.1) with ⟨rfl, e⟩ | ⟨hlm, eu, ev⟩
    · exact absurd ⟨rfl, 0, by simpa using e.symm⟩ hme.2
    have hex : ∀ l m : Fin 3, l ≠ m → ∃ j β, br j β = l ∧ br j (!β) = m := by decide
    obtain ⟨j, β, e₁, e₂⟩ := hex (r.symm l) (r.symm m) (r.symm.injective.ne hlm)
    refine ⟨.inr j, β, ?_, ?_⟩
    · show SameParam ((a (r (br j β))).1, σ τ (r (br j β)) (r (br j !β))) u
      rw [e₁, e₂, r.apply_symm_apply, r.apply_symm_apply, ← eu]
      exact su
    · show SameParam ((a (r (br j !β))).1, σ τ (r (br j !β)) (r (br j !!β))) v
      rw [Bool.not_not, e₁, e₂, r.apply_symm_apply, r.apply_symm_apply, ← ev]
      exact sv
  intro τ hτ τ' hτ' hne hne' D D' hD hD'
  have hcomp : ∀ x, (Q τ' x).1 = (Q τ x).1 := fun x => (hQcomp τ' x).trans (hQcomp τ x).symm
  rcases (mul_ne_zero (sub_ne_zero.2 hne) (sub_ne_zero.2 hne')).lt_or_gt with hside | hside
  swap
  · refine .inl (hD.isIso_of_floor hD' hcomp fun x y hxy hxy' => ?_)
    rw [hQcomp τ x, hQcomp τ y] at hxy
    rcases hpairs x y hxy hxy' with hn | ⟨j, β, j', β', rfl, rfl, hT⟩
    · rw [(((hVall τ hτ).2.2.1 x y hxy hxy').1 hn).1, (((hVall τ' hτ').2.2.1 x y hxy hxy').1 hn).1]
    · obtain ⟨h₁, h₂⟩ := htwinK τ hτ hne j β j' β' hT
      obtain ⟨h₃, h₄⟩ := htwinK τ' hτ' hne' j β j' β' hT
      refine floor_eq_floor_of_mul_pos h₂ h₄ (pos_of_mul_pos_right
        (a := k (r (br j β)) (r (br j' !β')) (r (br j !β)) ^ 2 * ((τ - τ₀) * (τ' - τ₀))) ?_
        (mul_nonneg (sq_nonneg _) hside.le))
      linarith [mul_pos h₁ h₃]
  -- the windows hold just the twins
  have hneigh : ∀ j β j' β', T (.inr j, β) = (.inr j', β') →
      GaussDiagram.IsNeighbourPair (Q τ) (.inr j, β) (.inr j', β') := by
    intro j β j' β' hT
    obtain ⟨⟨-, -, -, -, -, hout, -⟩, ⟨hc, -⟩, -⟩ := hVall τ hτ
    obtain ⟨j'', β'', hT', hbr', hot⟩ := htwin j β
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hT'.symm.trans hT)
    simp only [Sum.inr.injEq] at e₁ e₂
    subst e₁ e₂
    have hI : ∀ j β, σ τ (r (br j β)) (r (br j !β)) ∈
        Icc ((a (r (br j β))).2 - ε) ((a (r (br j β))).2 + ε) := fun j β =>
      interior_subset (hc _ _ (hbr j β)).1
    refine ⟨congrArg (fun l => (a (r l)).1) hbr', (a (r (br j β))).2 - ε, (a (r (br j β))).2 + ε,
      by linarith, hI j β, ?_, fun e => ?_, fun z hzx hzy hz m hm => ?_⟩
    · rw [← hbr']
      exact hI j'' β''
    · exact hTne j β (hT.trans (hinj τ hτ hne (.inr j, β) (.inr j'', β'')
        ⟨(congrArg (fun l => (a (r l)).1) hbr').symm, 0, by simpa using e.symm⟩).symm)
    obtain ⟨c | i, γ⟩ := z
    · refine hout (c, γ) ?_
      change (P τ (c, γ)).2 + m ∈ _ at hm
      change (P τ (c, γ)).1 = (a (r (br j β))).1 at hz
      rw [hz]
      simpa using hWcl _ _ hm (-m)
    · set l := r (br j β)
      set l' := r (br i γ)
      change (a l').1 = (a l).1 at hz
      change σ τ l' (r (br i !γ)) + m ∈ _ at hm
      have hsame : G.plane b (a l).1 (τ₀, σ τ l' (r (br i !γ)) + m) =
          G.plane b (a l').1 (τ₀, σ τ l' (r (br i !γ))) :=
        congrArg (surfaceCoord I A.model b) (by rw [← hz, G.shadow_add_int])
      have hll : l = l' := by_contra fun hne' => by
        rcases (hwin l l' _ hm _ (hI i γ)).2 hsame with ⟨hll, -⟩ | ⟨e₁, e₂⟩
        · exact hne' hll
        · exact (h.isMeeting hne').2 ⟨hz.symm, -m, by push_cast; linarith⟩
      have hs₀ : SameParam (Q τ₀ (.inr j, β)) (Q τ₀ (.inr i, γ)) := by
        rw [hQ₀, hQ₀]
        show SameParam (a l) (a l')
        rw [← hll]
        exact ⟨rfl, 0, by simp⟩
      exact hzy ((hcoin (.inr j, β) (.inr i, γ) hs₀ (Ne.symm hzx)).1.trans hT)
  -- signs and orders of three lines
  obtain ⟨e, he, hord₀⟩ := A.exists_height_order (A.mem_base b) hℓ hℓinj
  let X : Fin 3 → Fin 3 → ℝ := fun l m => Link.planeCross
    (partialParam (G.plane b (a (r l)).1) (τ₀, (a (r l)).2))
    (partialParam (G.plane b (a (r m)).1) (τ₀, (a (r m)).2))
  have hs : ∀ j, s (.inr j) = decide (0 < e * X (hi j) (lo j)) := fun j => by
    have hh : 0 < e * (G.height b (a (r (hi j))).1 (τ₀, (a (r (hi j))).2) -
        G.height b (a (r (lo j))).1 (τ₀, (a (r (lo j))).2)) := by
      refine hord₀ _ _ (hsh _) (hsh _) ?_
      have := hlt₀ j
      simp only [hQ₀] at this
      exact this
    refine decide_eq_decide.2 ((G.isMarkedAt_iff (h.isMeeting (hhilo j)) (hbase _)).trans ?_)
    refine ⟨fun hp => pos_of_mul_pos_right (a := (G.height b (a (r (hi j))).1
      (τ₀, (a (r (hi j))).2) - G.height b (a (r (lo j))).1 (τ₀, (a (r (lo j))).2)) ^ 2) ?_
      (sq_nonneg _), fun hp => pos_of_mul_pos_right (a := e ^ 2) ?_ (sq_nonneg _)⟩
    · simp only [X]
      linarith [mul_pos hp hh]
    · simp only [X] at hp
      linarith [mul_pos hp hh]
  have hX : ∀ l m, l ≠ m → X l m ≠ 0 := fun l m hlm => by
    have := (G.linearIndependent_velocity_plane_iff (h.isMeeting (r.injective.ne hlm)).1
      (hbase _)).1 (h.transverse _ _ (h.isMeeting (r.injective.ne hlm)))
    exact this
  have hanti : ∀ l m, X l m = -X m l := fun l m => by simp only [X, Link.planeCross]; ring
  obtain ⟨-, ⟨-, -, -, hflip⟩, -⟩ := hVall τ hτ
  have hK : ∀ l m n, l ≠ m → l ≠ n → m ≠ n →
      decide (σ τ (r l) (r n) < σ τ (r l) (r m)) = decide (0 < k (r l) (r m) (r n) * (τ - τ₀)) ∧
      decide (σ τ (r l) (r m) < σ τ (r l) (r n)) =
        decide (0 < -(k (r l) (r m) (r n) * (τ - τ₀))) := fun l m n hlm hln hmn => by
    have := hflip hne _ _ _ (r.injective.ne hlm) (r.injective.ne hln) (r.injective.ne hmn)
    rcases mul_pos_iff.1 this with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> constructor <;>
      refine decide_eq_decide.2 ⟨fun _ => ?_, fun _ => ?_⟩ <;> linarith
  -- two products with one factor in common compare by the others
  have key : ∀ {u u' x x' : ℝ}, u * x = u' * x' → u ≠ 0 → u' ≠ 0 → x ≠ 0 → x' ≠ 0 →
      (decide (0 < u) = decide (0 < u') ↔ decide (0 < e * x) = decide (0 < e * x')) := by
    intro u u' x x' hux hu hu' hx hx'
    simp only [decide_eq_decide]
    rcases lt_or_gt_of_ne hu with hu | hu <;> rcases lt_or_gt_of_ne hu' with hu' | hu' <;>
      rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hx' with hx' | hx' <;>
      rcases lt_or_gt_of_ne he with he' | he' <;>
      simp [mul_pos_iff, hu, hu', hx, hx', he', hu.not_gt, hu'.not_gt, hx.not_gt, hx'.not_gt,
        he'.not_gt] <;> nlinarith
  refine .inr (hD.isThirdMove hD' h₁₂ h₂₃ h₁₃ (hneigh 0 true 1 true q₁)
    (hneigh 0 false 2 true q₃) (hneigh 1 false 2 false q₅) ?_ ?_ (fun x => ?_)
    fun x y hxy hxy' => ?_)
  · show decide (σ τ (r 1) (r 0) < σ τ (r 1) (r 2)) =
      decide (σ τ (r 2) (r 0) < σ τ (r 2) (r 1)) ↔ s (.inr 0) = s (.inr 1)
    rw [(hK 1 2 0 (by decide) (by decide) (by decide)).1,
      (hK 2 1 0 (by decide) (by decide) (by decide)).1, hs, hs]
    refine key (x := X 0 1) (x' := X 0 2) ?_ (mul_ne_zero (hk _ _ _ (r.injective.ne (by decide))
      (r.injective.ne (by decide)) (r.injective.ne (by decide))) (sub_ne_zero.2 hne))
      (mul_ne_zero (hk _ _ _ (r.injective.ne (by decide)) (r.injective.ne (by decide))
        (r.injective.ne (by decide))) (sub_ne_zero.2 hne)) (hX _ _ (by decide)) (hX _ _ (by decide))
    have := hrel (r 1) (r 2) (r 0) (r.injective.ne (by decide)) (r.injective.ne (by decide))
      (r.injective.ne (by decide))
    change _ * X 1 0 = _ * X 2 0 at this
    rw [hanti 1 0, hanti 2 0] at this
    linear_combination -(τ - τ₀) * this
  · show decide (σ τ (r 0) (r 1) < σ τ (r 0) (r 2)) =
      decide (σ τ (r 1) (r 0) < σ τ (r 1) (r 2)) ↔ s (.inr 1) = s (.inr 2)
    rw [(hK 0 1 2 (by decide) (by decide) (by decide)).2,
      (hK 1 0 2 (by decide) (by decide) (by decide)).2, hs, hs]
    refine key (x := X 0 2) (x' := X 1 2) ?_ (neg_ne_zero.2 (mul_ne_zero (hk _ _ _
      (r.injective.ne (by decide)) (r.injective.ne (by decide)) (r.injective.ne (by decide)))
      (sub_ne_zero.2 hne))) (neg_ne_zero.2 (mul_ne_zero (hk _ _ _ (r.injective.ne (by decide))
        (r.injective.ne (by decide)) (r.injective.ne (by decide))) (sub_ne_zero.2 hne)))
      (hX _ _ (by decide)) (hX _ _ (by decide))
    have := hrel (r 0) (r 1) (r 2) (r.injective.ne (by decide)) (r.injective.ne (by decide))
      (r.injective.ne (by decide))
    change _ * X 0 2 = _ * X 1 2 at this
    linear_combination -(τ - τ₀) * this
  · rw [hcomp, hQcomp τ x, hQcomp τ (T x), hT₀]
  · rw [hQcomp τ' x, hQcomp τ' y] at hxy
    rcases hpairs x y hxy hxy' with hn | ⟨j, β, j', β', rfl, rfl, hT⟩
    · have hn' : ¬SameParam (Q τ₀ (T x)) (Q τ₀ (T y)) := by rwa [hT₀, hT₀]
      rw [(((hVall τ' hτ').2.2.1 x y hxy hxy').1 hn).1,
        (((hVall τ hτ).2.2.1 (T x) (T y) (by rwa [hT₀, hT₀]) fun e => hxy' (T.injective e)).1
          hn').1, hT₀, hT₀]
    · obtain ⟨h₁, h₂⟩ := htwinK τ hτ hne j β j' β' hT
      obtain ⟨h₃, h₄⟩ := htwinK τ' hτ' hne' j β j' β' hT
      have hTT : T (.inr j', β') = (.inr j, β) := by
        rw [← hT]
        exact LinkDiagram.triangleVisits_triangleVisits h₁₂ h₂₃ h₁₃ _
      rw [hT, hTT]
      refine floor_eq_floor_of_mul_pos h₄ (by rwa [abs_sub_comm]) (pos_of_mul_pos_right
        (a := k (r (br j β)) (r (br j' !β')) (r (br j !β)) ^ 2 * -((τ - τ₀) * (τ' - τ₀))) ?_
        (mul_nonneg (sq_nonneg _) (neg_pos.2 hside).le))
      linarith [mul_pos h₁ h₃]

/-- Round a triple point all times but its own are times of general position, and the Gauss
diagrams of the links at those times are virtually equivalent. -/
theorem IsTripleAt.exists_nhds_isVirtuallyEquivalent {S : ClosedOrientedManifold 2}
    {A : SurfaceAtlas S} {G : SurfaceFamily A} {τ₀ : ℝ} {a : Fin 3 → Fin G.numComponents × ℝ}
    (h : G.IsTripleAt τ₀ (a 0) (a 1) (a 2)) (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) :
    ∃ U ∈ 𝓝 τ₀, (∀ σ ∈ U, σ ≠ τ₀ → G.IsGenericAt σ) ∧
      ∀ σ ∈ U, ∀ σ' ∈ U, ∀ (hσ : σ ∈ Icc (0 : ℝ) 1) (hσ' : σ' ∈ Icc (0 : ℝ) 1)
        (D D' : GaussDiagram), D.IsGaussDiagramOf (G.linkAt hσ) →
          D'.IsGaussDiagramOf (G.linkAt hσ') → D.IsVirtuallyEquivalent D' := by
  obtain ⟨C, _, Q, s, hlist, V, hV, hmove⟩ := h.exists_thirdMove
    (ℓ := fun y : ThickenedSurface S => (y.2 : ℝ))
    (continuous_subtype_val.comp continuous_snd)
    (fun y y' hp hℓ => Prod.ext hp (Subtype.ext hℓ)) hτ₀
  obtain ⟨U, hU, hUall⟩ := eventually_iff_exists_mem.1
    ((h.eventually_isGenericAt hτ₀).and (hlist.and hV))
  refine ⟨U, hU, fun σ hσ => (hUall σ hσ).1, fun σ hσU σ' hσU' hσ hσ' D D' hD hD' => ?_⟩
  have hread : ∀ ρ ∈ U, ∀ (hρ : ρ ∈ Icc (0 : ℝ) 1) (D : GaussDiagram),
      D.IsGaussDiagramOf (G.linkAt hρ) → ρ ≠ τ₀ ∧ D.IsReadFrom (Q ρ) s := fun ρ hρU hρ D hD => by
    have hg := (isGeneric_linkAt_iff hρ).1 hD.1
    have hne : ρ ≠ τ₀ := fun he => (h.isMeeting (show (1 : Fin 3) ≠ 2 by decide)).2
      ((he ▸ hg).noTriple _ _ _ h.isMeeting_top_middle h.isMeeting_top_bottom)
    obtain ⟨hm, hlt, hs, hinj, hcov⟩ := (hUall ρ hρU).2.1 hne
    exact ⟨hne, ((⟨hm, hlt, hinj, hcov, hs⟩ : G.IsListing ρ (Q ρ) s).isGaussDiagramOf_linkAt_iff
      hρ hg).1 hD⟩
  obtain ⟨hne, hD⟩ := hread σ hσU hσ D hD
  obtain ⟨hne', hD'⟩ := hread σ' hσU' hσ' D' hD'
  rcases hmove σ (hUall σ hσU).2.2 σ' (hUall σ' hσU').2.2 hne hne' D D' hD hD' with hi | hm
  exacts [.rel _ _ (.inl hi), .rel _ _ (.inr (.inr (.inr hm)))]

end SurfaceFamily

end Canon
