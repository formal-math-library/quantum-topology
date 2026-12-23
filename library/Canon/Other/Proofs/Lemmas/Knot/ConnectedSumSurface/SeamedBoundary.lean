import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.SeamedInjective

/-!
# The glued line surfaces are boundary injective

A path of the glued surface between outer points that is homotopic into the outer torus is cut into
pieces along the seam, and so is the path of the torus. In the covering, either a piece can be
removed or the first pieces return to one wall, and then the first piece of the surface runs along
its line to the seam. Only the torus pieces that cross can fail to be removable; if one does, the
longitude of that side is null, every arc across the seam slides, and the torus may be replaced by
its union with the seam.

## Main results

* `Canon.ConnectedSumSurface.SeamedLines.exists_path_homotopic_outer`
-/

noncomputable section

open Set Filter Topology
open scoped Real unitInterval
open Canon.TorusExamples (expPair continuous_expPair expPair_add expPair_add_period)
open Path.Homotopic.Quotient (mk_trans mk_symm mk_refl trans_assoc refl_trans trans_refl trans_symm
  symm_trans)

namespace Canon.ConnectedSumSurface.SeamedLines

variable {M : Bool → Type} [∀ s, TopologicalSpace (M s)] {X : Type} [TopologicalSpace X]
  (S : SeamedLines M X)

/-- A loop near a point of the outer torus is null there. -/
theorem exists_nullLoops_outer (z : range S.outer) : ∃ N ∈ 𝓝 z, ∀ (a : range S.outer)
    (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a) := by
  obtain ⟨z₀, hz₀⟩ := z.2
  let w : ℝ × ℝ := ((z₀.1 : ℂ).arg, (z₀.2 : ℂ).arg)
  let Q : Set (ℝ × ℝ) := Ioo (w.1 - 1) (w.1 + 1) ×ˢ Ioo (w.2 - 1) (w.2 + 1)
  have hlh : IsLocalHomeomorph Circle.exp := Circle.isCoveringMap_exp.isLocalHomeomorph
  have hinj : InjOn expPair Q := by
    have key : ∀ {c x y : ℝ}, x ∈ Ioo (c - 1) (c + 1) → y ∈ Ioo (c - 1) (c + 1) →
        Circle.exp x = Circle.exp y → x = y := by
      intro c x y hx hy he
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
      have h3 := Real.two_le_pi
      have hlt : |(m : ℝ)| < 1 := by
        have hxy : |x - y| < 2 := abs_sub_lt_iff.2
          ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
        rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos (by linarith : 0 < 2 * π)] at hxy
        nlinarith [abs_nonneg (m : ℝ)]
      have : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
      simpa [this] using hm
    intro x hx y hy he
    exact Prod.ext (key hx.1 hy.1 (congrArg Prod.fst he)) (key hx.2 hy.2 (congrArg Prod.snd he))
  let e : range S.outer ≃ₜ Torus := S.isEmbedding_outer.toHomeomorph.symm
  let f : Q → range S.outer := fun q => e.symm (expPair q)
  have hopen : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo
  have hf : IsOpenEmbedding f := e.symm.isOpenEmbedding.comp <|
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_expPair.comp continuous_subtype_val) hinj.injective
      ((hlh.isOpenMap.prodMap hlh.isOpenMap).domRestrict hopen)
  refine ⟨range f, hf.isOpen_range.mem_nhds ⟨⟨w, by simp [Q]⟩, ?_⟩, fun a l hl => ?_⟩
  · show e.symm (Circle.exp _, Circle.exp _) = z
    rw [Circle.exp_arg, Circle.exp_arg]
    exact Subtype.ext hz₀
  · choose q hq using fun t => hl (mem_range_self t)
    have hqc : Continuous q := hf.isInducing.continuous_iff.2 (by
      simpa [Function.comp_def, hq] using l.continuous)
    have : SimplyConnectedSpace Q := by
      have := ((convex_Ioo (w.1 - 1) (w.1 + 1)).prod (convex_Ioo (w.2 - 1) (w.2 + 1))
        ).contractibleSpace ⟨w, by simp⟩
      infer_instance
    let l' : Path (q 0) (q 0) := ⟨⟨q, hqc⟩, rfl, hf.injective (by rw [hq, hq, l.source, l.target])⟩
    have ea : a = f (q 0) := l.source.symm.trans (hq 0).symm
    have h := ((SimplyConnectedSpace.paths_homotopic l' (Path.refl _)).map
      ⟨f, hf.continuous⟩).pathCast ea ea
    convert h using 1 <;> ext t
    · exact congrArg Subtype.val (hq t).symm
    · exact congrArg Subtype.val (l.source.symm.trans (hq 0).symm)

/-- Each half of the outer torus is locally path connected. -/
theorem locallyPathConnectedSpace_outerHalf [T2Space X] (s : Bool) :
    LocallyPathConnectedSpace ((Subtype.val ⁻¹' S.half s : Set (range S.outer))) := by
  let c : ℝ := bif s then π else 0
  have hc : ∀ u, SeamPaths.sideSign s * Real.cos (u + c) = -Real.cos u := fun u => by
    cases s <;> simp [c, SeamPaths.sideSign]
  let g : Icc (-(π / 2)) (π / 2) × Icc (-π) π →
      (Subtype.val ⁻¹' S.half s : Set (range S.outer)) := fun w =>
    ⟨⟨S.outer (expPair (w.1 + c, w.2)), mem_range_self _⟩,
      ⟨(S.surface s).torus (expPair (w.1 + c, w.2)), S.incl_torus s _ (by
        rw [seamSign_expPair, hc, neg_nonpos]
        exact Real.cos_nonneg_of_mem_Icc w.1.2)⟩⟩
  have hg : Continuous g :=
    ((S.outer.continuous.comp (continuous_expPair.comp (by fun_prop))).subtype_mk _).subtype_mk _
  have hsurj : Function.Surjective g := by
    rintro ⟨⟨_, z, rfl⟩, x, hx⟩
    obtain ⟨z', hz', rfl⟩ := (S.incl_mem_outer_iff s x).1 (hx ▸ mem_range_self z)
    obtain rfl := S.isEmbedding_outer.injective
      ((S.incl_torus s z' hz').symm.trans hx)
    let d : Circle := z'.1 * (Circle.exp c)⁻¹
    have hd : 0 ≤ (d : ℂ).re := by
      have hre : ∀ x : ℝ, (Circle.exp x : ℂ).re = Real.cos x := fun x => by
        simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      have hd' : z'.1 = Circle.exp ((d : ℂ).arg + c) := by
        rw [Circle.exp_add, Circle.exp_arg]
        simp [d]
      rw [seamSign, hd', hre, hc, neg_nonpos, ← hre, Circle.exp_arg] at hz'
      exact hz'
    refine ⟨(⟨(d : ℂ).arg, abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hd)⟩,
      ⟨(z'.2 : ℂ).arg, (Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩), ?_⟩
    refine Subtype.ext (Subtype.ext (congrArg S.outer ?_))
    show (Circle.exp ((d : ℂ).arg + c), Circle.exp (z'.2 : ℂ).arg) = z'
    rw [Circle.exp_add, Circle.exp_arg, Circle.exp_arg, inv_mul_cancel_right]
  have : LocallyPathConnectedSpace (Icc (-(π / 2)) (π / 2)) :=
    (convex_Icc (-(π / 2)) (π / 2)).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (Icc (-π) π) := (convex_Icc (-π) π).locallyPathConnectedSpace
  exact (hg.isClosedMap.isQuotientMap hg hsurj).locallyPathConnectedSpace

/-- Every path of the outer torus is a word. -/
theorem exists_word_outer [T2Space X] {a b : range S.outer} (γ : Path a b) :
    SeamPaths.HasWords (range S.outer) S.seam S.half (Path.Homotopic.Quotient.mk γ) := by
  refine SeamPaths.exists_word_of_local S.isClosed_half S.half_union S.half_inter
    S.isCompact_seam.isClosed (fun z hz => ?_) γ
  have := S.locallyPathConnectedSpace_outerHalf
  obtain ⟨N, hN, hl⟩ := S.exists_nullLoops_outer z
  exact SeamPaths.exists_nhds_hasWords S.half_union S.half_inter
    (fun s => S.seam_subset_half s hz) hN hl

variable (hincl : ∀ (s : Bool) {a b : M s} (γ δ : Path a b),
    (γ.map (S.incl s).continuous).Homotopic (δ.map (S.incl s).continuous) → γ.Homotopic δ)
  (hline : ∀ s, (S.surface s).IsLineInjective)
  (hmer : ∀ (s : Bool) {a b : M s} (γ γ' : Path a b) (L L' : C(I, ℝ × ℝ)), L 0 = L' 0 →
    (∀ t, (S.surface s).plane (L t) = γ t) → (∀ t, (S.surface s).plane (L' t) = γ' t) →
    γ.Homotopic γ' → (L 1).2 = (L' 1).2)

include hline in
/-- If the longitude of one side is null, every segment slides. -/
theorem isFlexible_of_translation (s : Bool) {a b : M s} (γ γ' : Path a b) (L L' : C(I, ℝ × ℝ))
    (h0 : L 0 = L' 0) (hL : ∀ t, (S.surface s).plane (L t) = γ t)
    (hL' : ∀ t, (S.surface s).plane (L' t) = γ' t) (h : γ.Homotopic γ')
    (hd : L' 1 = L 1 + (2 * π, 0)) : S.IsFlexible := by
  refine S.isFlexible_of_loop_null s fun k u => ?_
  set P := S.surface s
  set w := P.linePoint k u
  set d : ℝ × ℝ := (2 * π, 0)
  have hper : ∀ x, P.plane (x + d) = P.plane x := fun x =>
    congrArg P.torus (expPair_add_period x).1
  let A : Path w (L 0) := Path.segment _ _
  let B : Path (L 1) w := Path.segment _ _
  let B' : Path (L 1 + d) (w + d) := Path.segment _ _
  have hB : ∀ t, P.plane (B' t) = P.plane (B t) := fun t => by
    rw [← hper (B t)]
    congr 1
    show AffineMap.lineMap (L 1 + d) (w + d) (t : ℝ) = AffineMap.lineMap (L 1) w (t : ℝ) + d
    simp only [AffineMap.lineMap_apply_module]
    module
  let l : Path (P.plane w) (P.plane w) :=
    ((Path.segment w (w + d)).map P.plane.continuous).cast rfl (hper w).symm
  have hl : l.Homotopic (Path.refl _) := by
    have e1 := ((SimplyConnectedSpace.paths_homotopic
      ((A.trans ⟨L', h0.symm, hd⟩).trans B') (Path.segment w (w + d))).map P.plane).pathCast
        (rfl : P.plane w = P.plane w) (hper w).symm
    have e2 := (SimplyConnectedSpace.paths_homotopic
      ((A.trans ⟨L, rfl, rfl⟩).trans B) (Path.refl w)).map P.plane
    have ea : P.plane (L 0) = a := (hL 0).trans γ.source
    have eb : P.plane (L 1) = b := (hL 1).trans γ.target
    have e3 : (((A.map P.plane.continuous).cast rfl ea.symm).trans γ').trans
        ((B.map P.plane.continuous).cast eb.symm rfl) =
        (((A.trans ⟨L', h0.symm, hd⟩).trans B').map P.plane.continuous).cast rfl (hper w).symm := by
      ext t
      show _ = P.plane (((A.trans _).trans B') t)
      simp only [Path.trans_apply]
      split_ifs
      exacts [rfl, (hL' _).symm, (hB _).symm]
    have e4 : (((A.map P.plane.continuous).cast rfl ea.symm).trans γ).trans
        ((B.map P.plane.continuous).cast eb.symm rfl) =
        ((A.trans ⟨L, rfl, rfl⟩).trans B).map P.plane.continuous := by
      ext t
      show _ = P.plane (((A.trans _).trans B) t)
      simp only [Path.trans_apply]
      split_ifs
      exacts [rfl, (hL _).symm, rfl]
    have e5 := (((Path.Homotopic.refl ((A.map P.plane.continuous).cast rfl ea.symm)).hcomp
      h).hcomp (Path.Homotopic.refl ((B.map P.plane.continuous).cast eb.symm rfl)))
    rw [e3, e4] at e5
    refine (e1.symm.trans e5.symm).trans (e2.trans ?_)
    convert Path.Homotopic.refl (Path.refl (P.plane w)) using 1
    ext t
    rfl
  obtain ⟨k', hk', e₀, e₁, hhom⟩ := hline s (Path.refl (P.line k u))
    (Path.segment w (w + d)).toContinuousMap
    (by
      show P.plane (Path.segment w (w + d) 0) = _
      rw [Path.source]
      rfl)
    (by
      show P.plane (Path.segment w (w + d) 1) = _
      rw [Path.target, hper]
      rfl) (by
      exact hl.symm)
  have hw0 : (Path.segment w (w + d)).toContinuousMap 0 = w := Path.source _
  have hw1 : (Path.segment w (w + d)).toContinuousMap 1 = w + d := Path.target _
  obtain rfl : k' = k := by
    rw [hw0, P.level_linePoint] at hk'
    exact_mod_cast hk'.symm
  have hu1 : ((Path.segment w (w + d)).toContinuousMap 1).1 = u + 2 * π := by
    rw [hw1]
    rfl
  have hu0 : ((Path.segment w (w + d)).toContinuousMap 0).1 = u := by
    rw [hw0]
    rfl
  have key : ∀ x0 x1 : ℝ, x0 = u → x1 = u + 2 * π →
      ∀ (e₀ : P.line k' x0 = P.line k' u) (e₁ : P.line k' x1 = P.line k' u),
        (Path.refl (P.line k' u)).Homotopic ((P.linePath k' x0 x1).cast e₀.symm e₁.symm) →
        ∃ e : P.line k' (u + 2 * π) = P.line k' u,
          ((P.linePath k' u (u + 2 * π)).cast rfl e.symm).Homotopic (Path.refl _) := by
    rintro _ _ rfl rfl e₀ e₁ h
    exact ⟨e₁, h.symm⟩
  exact key _ _ hu0 hu1 e₀ e₁ hhom

variable [T2Space X] [∀ s, LocallyPathConnectedSpace (S.surface s).carrier]
  (hnull : ∀ z : S.glued, ∃ N ∈ 𝓝 z, ∀ (a : S.glued) (l : Path a a),
    range l ⊆ N → l.Homotopic (Path.refl a))
  {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  {p : E → X} (hp : IsCoveringMap p) (hsurj : Function.Surjective p)
  {c : S.seam × Ioo (-1 : ℝ) 1 → X} (hc : IsOpenEmbedding c)
  (hc0 : ∀ x : S.seam, c (x, ⟨0, by simp⟩) = x)
  (hside : ∀ s, ∀ z ∈ range c,
    z ∈ S.half s ↔ 0 ≤ SeamPaths.sideSign s * TwoSidedLift.height c z)

omit [T2Space X] [∀ s, LocallyPathConnectedSpace (S.surface s).carrier] in
include hincl hline hmer in
/-- Unless every segment slides, a piece of the outer torus that returns to the seam is homotopic
into it. -/
theorem exists_path_in_seam_outer (hflex : ¬ S.IsFlexible) {U : Set X}
    (hU : U ⊆ range S.outer) (hTU : range S.outer ⊆ U) (s : Bool) (a b : U)
    (_ : (a : X) ∈ S.seam) (_ : (b : X) ∈ S.seam) (α : Path a b)
    (hα : ∀ t, (α t : X) ∈ S.half s) (β : Path (a : X) b) (hβ : ∀ t, β t ∈ S.seam)
    (hαβ : (α.map continuous_subtype_val).Homotopic β) :
    ∃ η : Path a b, (∀ t, (η t : X) ∈ S.seam) ∧
      (Path.Homotopic.Quotient.mk α).map (SeamPaths.incl U) =
        (Path.Homotopic.Quotient.mk η).map (SeamPaths.incl U) := by
  set P := S.surface s
  have hemb := (S.isClosedEmbedding_incl s).isInducing
  choose A hA using hα
  choose B hB using fun t => S.seam_subset_half s (hβ t)
  have hAc : Continuous A := hemb.continuous_iff.2 (by
    simpa [Function.comp_def, hA] using α.continuous.subtype_val)
  have hBc : Continuous B := hemb.continuous_iff.2 (by
    simpa [Function.comp_def, hB] using β.continuous)
  have hinj := (S.isClosedEmbedding_incl s).injective
  let α' : Path (A 0) (A 1) := ⟨⟨A, hAc⟩, rfl, rfl⟩
  have ea : S.incl s (A 0) = a := (hA 0).trans (congrArg Subtype.val α.source)
  have eb : S.incl s (A 1) = b := (hA 1).trans (congrArg Subtype.val α.target)
  let β' : Path (A 0) (A 1) := ⟨⟨B, hBc⟩, hinj ((hB 0).trans (β.source.trans ea.symm)),
    hinj ((hB 1).trans (β.target.trans eb.symm))⟩
  have hαβ' : α'.Homotopic β' := hincl s _ _ (by
    have := hαβ.pathCast ea eb
    convert this using 1 <;> ext t
    exacts [hA t, hB t])
  choose za hza0 hza using fun t => (S.incl_mem_outer_iff s (A t)).1 (hA t ▸ hU (α t).2)
  choose zb hzb0 hzb using fun t => (S.incl_mem_seam_iff s (B t)).1 (hB t ▸ hβ t)
  obtain ⟨w, hw⟩ : ∃ w, P.plane w = A 0 := by
    refine ⟨(((za 0).1 : ℂ).arg, ((za 0).2 : ℂ).arg), ?_⟩
    show P.torus (Circle.exp _, Circle.exp _) = _
    rw [Circle.exp_arg, Circle.exp_arg]
    exact (hza 0).symm
  obtain ⟨L, hL0, hL⟩ := P.exists_plane_lift ⟨A, hAc⟩ (fun t => ⟨za t, (hza t).symm⟩) hw
  obtain ⟨L', hL'0, hL'⟩ := P.exists_plane_lift ⟨B, hBc⟩ (fun t => ⟨zb t, (hzb t).symm⟩)
    (w := w) (hw.trans β'.source.symm)
  have hneg : ∀ v ∈ uIcc (L 0).1 (L 1).1, SeamPaths.sideSign s * Real.cos v ≤ 0 :=
    forall_uIcc_of_forall (P := fun v => SeamPaths.sideSign s * Real.cos v ≤ 0)
      ⟨fun t => (L t).1, by fun_prop⟩ fun t => by
        show SeamPaths.sideSign s * Real.cos (L t).1 ≤ 0
        rw [← seamSign_expPair s (L t), show expPair (L t) = za t from
          P.isEmbedding_torus.injective ((hL t).trans (hza t))]
        exact hza0 t
  have hnn : ∀ v ∈ uIcc (L' 0).1 (L' 1).1, 0 ≤ SeamPaths.sideSign s * Real.cos v :=
    forall_uIcc_of_forall (P := fun v => 0 ≤ SeamPaths.sideSign s * Real.cos v)
      ⟨fun t => (L' t).1, by fun_prop⟩ fun t => by
        show 0 ≤ SeamPaths.sideSign s * Real.cos (L' t).1
        rw [← seamSign_expPair s (L' t), show expPair (L' t) = zb t from
          P.isEmbedding_torus.injective ((hL' t).trans (hzb t))]
        exact hzb0 t
  have h2 : (L 1).2 = (L' 1).2 :=
    hmer s α' β' L L' (hL0.trans hL'0.symm) hL hL' hαβ'
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst (P.isEmbedding_torus.injective
    (((hL 1).trans α'.target).trans ((hL' 1).trans β'.target).symm) :
      expPair (L 1) = expPair (L' 1)))
  have hs0 : SeamPaths.sideSign s ≠ 0 := by cases s <;> simp [SeamPaths.sideSign]
  have hl1 := abs_le.1 (abs_sub_le_pi hs0 hneg)
  have hl2 := abs_le.1 (abs_sub_le_pi (g := -SeamPaths.sideSign s) (neg_ne_zero.2 hs0)
    fun v hv => by linarith [hnn v hv])
  rw [hL'0] at hl2
  rw [hL0] at hl1
  have hn' : n = -1 ∨ n = 0 ∨ n = 1 := by
    have h1 : (n : ℝ) * (2 * π) ≤ 1 * (2 * π) := by linarith
    have h1' : -1 * (2 * π) ≤ (n : ℝ) * (2 * π) := by linarith
    have hn1 : n ≤ 1 := by exact_mod_cast le_of_mul_le_mul_right h1 Real.two_pi_pos
    have hn2 : -1 ≤ n := by exact_mod_cast le_of_mul_le_mul_right h1' Real.two_pi_pos
    omega
  rcases hn' with rfl | rfl | rfl
  · refine absurd (S.isFlexible_of_translation hline s α' β' L L' (hL0.trans hL'0.symm) hL hL'
      hαβ' (Prod.ext ?_ ?_)) hflex
    · show (L' 1).1 = (L 1).1 + 2 * π
      rw [hn]
      push_cast
      ring
    · show (L' 1).2 = (L 1).2 + 0
      rw [h2, add_zero]
  · -- the straight segment lies in both halves
    have h1 : L 1 = L' 1 := Prod.ext (by simpa using hn) h2
    let T : Path (L 0) (L 1) := Path.segment _ _
    have hTu : ∀ t, (T t).1 ∈ uIcc (L 0).1 (L 1).1 := fun t => by
      rw [← segment_eq_uIcc, ← Path.range_segment]
      exact ⟨t, by simp [T, Path.segment, AffineMap.lineMap_apply_module]⟩
    have hTout : ∀ t, seamSign s (expPair (T t)) ≤ 0 := fun t => by
      rw [seamSign_expPair]
      exact hneg _ (hTu t)
    have hTseam : ∀ t, S.incl s (P.plane (T t)) ∈ S.seam := fun t => by
      refine (S.incl_mem_seam_iff s _).2 ⟨expPair (T t), ?_, rfl⟩
      rw [seamSign_expPair]
      refine hnn _ ?_
      rw [← h1, hL'0, ← hL0]
      exact hTu t
    have ea' : a = ⟨S.incl s (P.plane (L 0)), hTU ((S.incl_mem_outer_iff s _).2
        ⟨_, (Path.source T) ▸ hTout 0, rfl⟩)⟩ :=
      Subtype.ext (ea.symm.trans (congrArg (S.incl s) (hL 0).symm))
    have eb' : b = ⟨S.incl s (P.plane (L 1)), hTU ((S.incl_mem_outer_iff s _).2
        ⟨_, (Path.target T) ▸ hTout 1, rfl⟩)⟩ :=
      Subtype.ext (eb.symm.trans (congrArg (S.incl s) (hL 1).symm))
    let f : C(I, U) := ⟨fun t => ⟨S.incl s (P.plane (T t)),
      hTU ((S.incl_mem_outer_iff s _).2 ⟨_, hTout t, rfl⟩)⟩, by fun_prop⟩
    refine ⟨Path.cast ⟨f, Subtype.ext (by simp [f]), Subtype.ext (by simp [f])⟩ ea' eb',
      fun t => hTseam t, ?_⟩
    refine Path.Homotopic.Quotient.eq.2 ?_
    have h := (((SimplyConnectedSpace.paths_homotopic ⟨L, rfl, rfl⟩ T).map P.plane).map
      (S.incl s)).pathCast (congrArg Subtype.val ea') (congrArg Subtype.val eb')
    have e1 : α.map continuous_subtype_val =
        (((⟨L, rfl, rfl⟩ : Path (L 0) (L 1)).map P.plane.continuous).map
          (S.incl s).continuous).cast (congrArg Subtype.val ea') (congrArg Subtype.val eb') := by
      ext t
      show (α t : X) = S.incl s (P.plane (L t))
      rw [hL t]
      exact (hA t).symm
    exact (e1 ▸ h :)
  · refine absurd (S.isFlexible_of_translation hline s β' α' L' L (hL'0.trans hL0.symm) hL' hL
      hαβ'.symm (Prod.ext ?_ ?_)) hflex
    · show (L 1).1 = (L' 1).1 + 2 * π
      rw [hn]
      push_cast
      ring
    · show (L 1).2 = (L' 1).2 + 0
      rw [h2, add_zero]

omit [T2Space X] [∀ s, LocallyPathConnectedSpace (S.surface s).carrier] in
include hincl hline in
/-- A piece of the glued surface that is homotopic to a piece of a set between the outer torus and
its union with the seam follows a line, and the piece of the set, in the plane. -/
theorem exists_lift_piece {U : Set X} (hU : U ⊆ range S.outer ∪ S.seam) {s : Bool}
    {a b : S.glued} (γ : Path a b) (hγ : ∀ t, (γ t : X) ∈ S.half s) (β : Path (a : X) b)
    (hβ : ∀ t, β t ∈ S.half s ∧ β t ∈ U) (h : (γ.map continuous_subtype_val).Homotopic β) :
    ∃ (L : C(I, ℝ × ℝ)) (k : ℤ) (ea : S.toGlued s ((S.surface s).line k (L 0).1) = a)
      (eb : S.toGlued s ((S.surface s).line k (L 1).1) = b),
      (∀ t, S.incl s ((S.surface s).plane (L t)) = β t) ∧
      (∀ t, β t ∈ range S.outer → seamSign s (expPair (L t)) ≤ 0) ∧
      (∀ t, β t ∈ S.seam → 0 ≤ seamSign s (expPair (L t))) ∧
      Path.Homotopic.Quotient.mk γ = .mk ((S.seg s k (L 0).1 (L 1).1).cast ea.symm eb.symm) := by
  obtain ⟨x, y, rfl, rfl, γ', rfl⟩ := S.exists_sidePath s γ hγ
  let P := S.surface s
  choose B hB using fun t => (hβ t).1
  have hBc : Continuous B := (S.isClosedEmbedding_incl s).isInducing.continuous_iff.2 (by
    simpa [Function.comp_def, hB] using β.continuous)
  have hinj := (S.isClosedEmbedding_incl s).injective
  let δ : Path (x : M s) y :=
    ⟨⟨B, hBc⟩, hinj ((hB 0).trans β.source :), hinj ((hB 1).trans β.target :)⟩
  have hδ := S.homotopic_side hincl s γ' rfl rfl δ β hB h
  have hT : ∀ t, ∃ z, B t = P.torus z := fun t => by
    rcases hU (hβ t).2 with hT | hC
    · obtain ⟨z, -, hz⟩ := (S.incl_mem_outer_iff s _).1 ((hB t).symm ▸ hT)
      exact ⟨z, hz⟩
    · obtain ⟨z, -, hz⟩ := (S.incl_mem_seam_iff s _).1 ((hB t).symm ▸ hC)
      exact ⟨z, hz⟩
  choose z hz using hT
  obtain ⟨w, hw⟩ : ∃ w, P.plane w = x := by
    refine ⟨(((z 0).1 : ℂ).arg, ((z 0).2 : ℂ).arg), ?_⟩
    show P.torus (Circle.exp _, Circle.exp _) = _
    rw [Circle.exp_arg, Circle.exp_arg]
    exact (hz 0).symm.trans δ.source
  obtain ⟨L, -, hL⟩ := P.exists_plane_lift δ.toContinuousMap (fun t => ⟨z t, (hz t).symm⟩)
    (w := w) (hw.trans δ.source.symm)
  obtain ⟨k, -, e₀, e₁, hγ'⟩ := hline s γ' L ((hL 0).trans δ.source) ((hL 1).trans δ.target) (by
    convert hδ using 1
    ext t
    exact hL t)
  have hinc : ∀ t, S.incl s (P.plane (L t)) = β t := fun t => by rw [hL]; exact hB t
  refine ⟨L, k, congrArg _ e₀, congrArg _ e₁, hinc, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · obtain ⟨z', hz', e⟩ := (S.incl_mem_outer_iff s _).1 ((hinc t).symm ▸ ht)
    rwa [show expPair (L t) = z' from P.isEmbedding_torus.injective e]
  · obtain ⟨z', hz', e⟩ := (S.incl_mem_seam_iff s _).1 ((hinc t).symm ▸ ht)
    rwa [show expPair (L t) = z' from P.isEmbedding_torus.injective e]
  · refine Path.Homotopic.Quotient.eq.2 ?_
    convert hγ'.map (S.toGlued s) using 1 <;> ext t <;> rfl

variable {S} in
omit [T2Space X] [∀ s, LocallyPathConnectedSpace (S.surface s).carrier] in
/-- Renaming the ends keeps sliding. -/
theorem Slides.cast {a b a' b' : S.glued} {γ : Path a b} (h : S.Slides (.mk γ)) (ea : a' = a)
    (eb : b' = b) : S.Slides (.mk (γ.cast ea eb)) := by
  subst ea eb
  exact h

omit [T2Space X] [∀ s, LocallyPathConnectedSpace (S.surface s).carrier] in
include hincl hline in
/-- A single piece between outer points slides. -/
theorem slides_piece {U : Set X} (hU : U ⊆ range S.outer ∪ S.seam)
    (hflex : ¬ U ⊆ range S.outer → S.IsFlexible) {s : Bool} {a b : S.glued}
    (ha : (a : X) ∈ range S.outer) (hb : (b : X) ∈ range S.outer) (γ : Path a b)
    (hγ : ∀ t, (γ t : X) ∈ S.half s) (β : Path (a : X) b)
    (hβ : ∀ t, β t ∈ S.half s ∧ β t ∈ U) (h : (γ.map continuous_subtype_val).Homotopic β) :
    S.Slides (Path.Homotopic.Quotient.mk γ) := by
  obtain ⟨L, k, ea, eb, -, hout, -, hγL⟩ := S.exists_lift_piece hincl hline hU γ hγ β hβ h
  rw [hγL]
  refine Slides.cast ?_ ea.symm eb.symm
  by_cases hT : U ⊆ range S.outer
  · refine S.slides_seg_of_nonpos s k (forall_uIcc_of_forall
      (P := fun v => SeamPaths.sideSign s * Real.cos v ≤ 0) ⟨fun t => (L t).1, by fun_prop⟩
      fun t => ?_)
    show SeamPaths.sideSign s * Real.cos (L t).1 ≤ 0
    rw [← seamSign_expPair s (L t)]
    exact hout t (hT (hβ t).2)
  · refine hflex hT s k _ _ ?_ ?_ <;> rw [← seamSign_expPair s]
    exacts [hout 0 (β.source.symm ▸ ha), hout 1 (β.target.symm ▸ hb)]

omit [T2Space X] [∀ s, LocallyPathConnectedSpace (S.surface s).carrier] in
include hincl hline in
/-- A first piece that ends on the wall where the piece of the set ends runs along its line: it
slides to an end of an arc of the seam and goes on in that arc. -/
theorem exists_corner {U : Set X} (hU : U ⊆ range S.outer ∪ S.seam)
    (hflex : ¬ U ⊆ range S.outer → S.IsFlexible) {s : Bool} {a m : S.glued} {m' : U}
    (ha : (a : X) ∈ range S.outer) (hm : (m : X) ∈ S.seam) (γ : Path a m)
    (hγ : ∀ t, (γ t : X) ∈ S.half s) (ω : Path (a : X) m')
    (hω : ∀ t, ω t ∈ S.half s ∧ ω t ∈ U) (η : Path (m' : X) m) (hη : ∀ t, η t ∈ S.seam)
    (h : (γ.map continuous_subtype_val).Homotopic (ω.trans η)) :
    ∃ (v : S.glued) (δ : Path a v) (P : Path v m), (∀ t, (δ t : X) ∈ range S.outer) ∧
      (∀ t, (P t : X) ∈ S.seam) ∧
      Path.Homotopic.Quotient.mk γ = (Path.Homotopic.Quotient.mk δ).trans (.mk P) := by
  have hU' : U ∪ S.seam ⊆ range S.outer ∪ S.seam :=
    union_subset hU subset_union_right
  obtain ⟨L, k, ea, eb, hinc, hout, hseam, hγL⟩ := S.exists_lift_piece hincl hline hU' γ hγ
    (ω.trans η) (fun t => by
      rw [Path.trans_apply]
      split_ifs
      exacts [⟨(hω _).1, Or.inl (hω _).2⟩, ⟨S.seam_subset_half s (hη _), Or.inr (hη _)⟩]) h
  rw [hγL]
  clear hγL h
  have hg : SeamPaths.sideSign s = 1 ∨ SeamPaths.sideSign s = -1 := by
    cases s <;> simp [SeamPaths.sideSign]
  obtain ⟨uc, huc, hua, hub⟩ : ∃ uc : ℝ, SeamPaths.sideSign s * Real.cos uc ≤ 0 ∧
      S.Slides (Path.Homotopic.Quotient.mk (S.seg s k (L 0).1 uc)) ∧
      ∀ v ∈ uIcc uc (L 1).1, 0 ≤ SeamPaths.sideSign s * Real.cos v := by
    rcases em (U ⊆ range S.outer) with hT | hT
    · -- the lift of the junction
      let h2 : C(I, I) := ⟨fun t => ⟨(t : ℝ) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩,
        by fun_prop⟩
      let h2' : C(I, I) := ⟨fun t => ⟨(1 + (t : ℝ)) / 2, by linarith [t.2.1], by
        linarith [t.2.2]⟩, by fun_prop⟩
      have hfst : ∀ t, SeamPaths.sideSign s * Real.cos (L (h2 t)).1 ≤ 0 := fun t => by
        rw [← seamSign_expPair s]
        refine hout _ ?_
        rw [Path.trans_apply, dif_pos (show ((h2 t : I) : ℝ) ≤ 1 / 2 by
          show (t : ℝ) / 2 ≤ 1 / 2
          linarith [t.2.2])]
        exact hT (hω _).2
      have hsnd : ∀ t, 0 ≤ SeamPaths.sideSign s * Real.cos (L (h2' t)).1 := fun t => by
        rw [← seamSign_expPair s]
        refine hseam _ ?_
        rw [Path.trans_apply]
        split_ifs with ht
        · have : (t : ℝ) = 0 := by
            have : (1 + (t : ℝ)) / 2 ≤ 1 / 2 := ht
            linarith [t.2.1]
          have e : ∀ h, ω (⟨2 * ((1 + (t : ℝ)) / 2), h⟩ : I) = η 0 := fun h => by
            rw [show (⟨2 * ((1 + (t : ℝ)) / 2), h⟩ : I) = 1 from
              Subtype.ext (by show 2 * ((1 + (t : ℝ)) / 2) = 1; linarith),
              Path.target, Path.source]
          exact (e _).symm ▸ hη 0
        · exact hη _
      refine ⟨(L (h2 1)).1, hfst 1, S.slides_seg_of_nonpos s k ?_, ?_⟩
      · have := forall_uIcc_of_forall (P := fun v => SeamPaths.sideSign s * Real.cos v ≤ 0)
          ⟨fun t => (L (h2 t)).1, by fun_prop⟩ hfst
        simpa [h2] using this
      · have := forall_uIcc_of_forall (P := fun v => 0 ≤ SeamPaths.sideSign s * Real.cos v)
          ⟨fun t => (L (h2' t)).1, by fun_prop⟩ hsnd
        simp only [ContinuousMap.coe_mk] at this
        rwa [show h2' 0 = h2 1 from Subtype.ext (by simp [h2, h2']),
          show h2' 1 = 1 from Subtype.ext (by simp [h2'])] at this
    · obtain ⟨j, hj⟩ := exists_seamEnd hg (u := (L 1).1) (by
        rw [← seamSign_expPair s]
        exact hseam 1 (by rw [Path.target]; exact hm))
      refine ⟨seamEnd j, by rw [cos_seamEnd, mul_zero],
        hflex hT s k _ _ ?_ (by rw [cos_seamEnd, mul_zero]),
        fun v hv => hj v (uIcc_comm (seamEnd j) (L 1).1 ▸ hv)⟩
      rw [← seamSign_expPair s]
      exact hout 0 (by rw [Path.source]; exact ha)
  obtain ⟨δ, hδ, hδq⟩ := hua
  refine ⟨S.toGlued s ((S.surface s).line k uc), δ.cast ea.symm rfl,
    ((((Path.segment uc (L 1).1).map ((S.surface s).line k).continuous).map
      (S.toGlued s).continuous)).cast rfl eb.symm, fun t => hδ t,
    fun t => S.seg_mem_seam s k hub t, ?_⟩
  generalize hp' : ((Path.segment uc (L 1).1).map ((S.surface s).line k).continuous).map
    (S.toGlued s).continuous = p'
  have hcomp : Path.Homotopic.Quotient.mk (S.seg s k (L 0).1 (L 1).1) =
      (Path.Homotopic.Quotient.mk δ).trans (.mk p') := by
    rw [← hδq, ← hp', ← S.seg_eq_segment, S.seg_trans]
  have key : ∀ {a b m a' b' : S.glued} (ea : a' = a) (eb : b' = b) (q : Path a b) (δ : Path a m)
      (r : Path m b), Path.Homotopic.Quotient.mk q = (Path.Homotopic.Quotient.mk δ).trans (.mk r) →
      Path.Homotopic.Quotient.mk (q.cast ea eb) =
        (Path.Homotopic.Quotient.mk (δ.cast ea rfl)).trans (.mk (r.cast rfl eb)) := by
    rintro _ _ _ _ _ rfl rfl q δ r h
    exact h
  exact key ea.symm eb.symm _ _ _ hcomp

omit [∀ s, LocallyPathConnectedSpace (S.surface s).carrier] in
include hincl hline hp hsurj hc hc0 hside in
/-- Induction on the number of pieces in the surface. -/
theorem slides_of_word {U : Set X} (hTU : range S.outer ⊆ U) (hU : U ⊆ range S.outer ∪ S.seam)
    (hflex : ¬ U ⊆ range S.outer → S.IsFlexible)
    (hretU : ∀ (s : Bool) (a b : U), (a : X) ∈ S.seam → (b : X) ∈ S.seam → ∀ α : Path a b,
      (∀ t, (α t : X) ∈ S.half s) → ∀ β : Path (a : X) b, (∀ t, β t ∈ S.seam) →
      (α.map continuous_subtype_val).Homotopic β →
      ∃ η : Path a b, (∀ t, (η t : X) ∈ S.seam) ∧
        (Path.Homotopic.Quotient.mk α).map (SeamPaths.incl U) =
          (Path.Homotopic.Quotient.mk η).map (SeamPaths.incl U))
    {n : ℕ} {s e : Bool} {a b : S.glued} {q : Path.Homotopic.Quotient a b}
    (hn : SeamPaths.Word S.glued S.seam S.half n s e q) (ha : (a : X) ∈ range S.outer)
    (hb : (b : X) ∈ range S.outer) {l : ℕ}
    {r : Path.Homotopic.Quotient (⟨a, hTU ha⟩ : U) ⟨b, hTU hb⟩}
    (hl : SeamPaths.Word U S.seam S.half l s e r)
    (hqr : r.map (SeamPaths.incl U) = q.map (SeamPaths.incl S.glued)) : S.Slides q := by
  classical
  induction n using Nat.strong_induction_on generalizing s e a b q l r with | _ n ih =>
  have := S.locallyPathConnectedSpace_seam
  let R : ∀ {a b : U}, Path.Homotopic.Quotient a b → Path.Homotopic.Quotient a b → Prop :=
    fun {_ _} q q' => q.map (SeamPaths.incl U) = q'.map (SeamPaths.incl U)
  have hcongr : ∀ {a m b : U} {q q' : Path.Homotopic.Quotient a m}
      {r r' : Path.Homotopic.Quotient m b}, R q q' → R r r' → R (q.trans r) (q'.trans r') :=
    fun h h' => by
      simp only [R, SeamPaths.map_incl_trans] at *
      rw [h, h']
  -- the word of the set with fewest pieces
  have hex : ∃ l, ∃ r : Path.Homotopic.Quotient (⟨a, hTU ha⟩ : U) ⟨b, hTU hb⟩,
      SeamPaths.Word U S.seam S.half l s e r ∧
        r.map (SeamPaths.incl U) = q.map (SeamPaths.incl S.glued) := ⟨l, r, hl, hqr⟩
  obtain ⟨l, ⟨r, hl, hqr⟩, hmin⟩ : ∃ l, (∃ r : Path.Homotopic.Quotient (⟨a, hTU ha⟩ : U)
      ⟨b, hTU hb⟩, SeamPaths.Word U S.seam S.half l s e r ∧
        r.map (SeamPaths.incl U) = q.map (SeamPaths.incl S.glued)) ∧
      ∀ j < l, ¬ ∃ r : Path.Homotopic.Quotient (⟨a, hTU ha⟩ : U) ⟨b, hTU hb⟩,
        SeamPaths.Word U S.seam S.half j s e r ∧
          r.map (SeamPaths.incl U) = q.map (SeamPaths.incl S.glued) :=
    ⟨_, Nat.find_spec hex, fun _ => Nat.find_min hex⟩
  cases hn with
  | one γ hγ =>
    obtain ⟨ω, hω, hrω⟩ := SeamPaths.exists_rel_mem_half S.isCompact_seam hc hc0 hside hp
      (R := R) (fun _ => rfl) hcongr hretU (fun h h' => h.trans h') (fun h => h) hsurj hl
      (γ.map continuous_subtype_val) hγ hqr
    exact S.slides_piece hincl hline hU hflex ha hb γ hγ (ω.map continuous_subtype_val)
      (fun t => ⟨hω t, (ω t).2⟩) (Path.Homotopic.Quotient.eq.1 (hqr.symm.trans hrω))
  | @cons n _ _ _ m _ γ hγ hm q' w =>
    cases hl with
    | one ω hω =>
      obtain ⟨δ, hδ, hqδ⟩ := S.exists_mem_half_glued hincl hline hp hsurj hc hc0 hside
        (SeamPaths.Word.cons γ hγ hm w) (ω.map continuous_subtype_val) hω hqr.symm
      rw [hqδ] at hqr ⊢
      exact S.slides_piece hincl hline hU hflex ha hb δ hδ (ω.map continuous_subtype_val)
        (fun t => ⟨hω t, (ω t).2⟩) (Path.Homotopic.Quotient.eq.1 hqr.symm)
    | @cons l _ _ _ m' _ ω hω hm' r' w' =>
      obtain ⟨e₀, he₀⟩ := hsurj (a : X)
      let x : p ⁻¹' {(m : X)} := hp.monodromy
        (.mk (γ.map (SeamPaths.incl S.glued).continuous)) ⟨e₀, he₀⟩
      let x' : p ⁻¹' {(m' : X)} := hp.monodromy
        (.mk (ω.map (SeamPaths.incl U).continuous)) ⟨e₀, he₀⟩
      rcases SeamPaths.reduce_or_isBeyond S.isCompact_seam hc hc0 hside hp
        (R := fun {_ _} => Eq) (fun _ => rfl) (fun h h' => h ▸ h' ▸ rfl)
        (fun s a b ha hb α hα β hβ h =>
          (S.exists_path_in_seam_glued hincl hline s a b ha hb α hα β hβ h).imp fun _ h =>
            ⟨h.1, Path.Homotopic.Quotient.eq.2 h.2⟩) w hm x with hred | hbey
      · obtain ⟨j, hj, q₁, hq₁, hjw⟩ := hred a γ (by rwa [Bool.not_not])
        rw [Bool.not_not] at hjw
        subst hq₁
        exact ih j (by omega) hjw ha hb (SeamPaths.Word.cons ω hω hm' w') hqr
      rcases SeamPaths.reduce_or_isBeyond S.isCompact_seam hc hc0 hside hp
        (R := R) (fun _ => rfl) hcongr hretU w' hm' x' with hred' | hbey'
      · obtain ⟨j, hj, r₁, hr₁, hjw⟩ := hred' _ ω (by rwa [Bool.not_not])
        rw [Bool.not_not] at hjw
        exact absurd ⟨r₁, hjw, (show _ = _ from hr₁).symm.trans hqr⟩ (hmin j (by omega))
      have hmC : p x.1 ∈ S.seam := by rw [show p x.1 = m from x.2]; exact hm
      have hmC' : p x'.1 ∈ S.seam := by rw [show p x'.1 = m' from x'.2]; exact hm'
      let L := hp.liftPath (γ.map (SeamPaths.incl S.glued).continuous) e₀
        ((Path.source _).trans he₀.symm)
      let N := hp.liftPath (ω.map (SeamPaths.incl U).continuous) e₀
        ((Path.source _).trans he₀.symm)
      have hpL : ∀ t, p (L t) = γ t := congrFun (hp.liftPath_lifts _ _ _)
      have hpN : ∀ t, p (N t) = ω t := congrFun (hp.liftPath_lifts _ _ _)
      have hL0 : L 0 = e₀ := hp.liftPath_zero ..
      have hN0 : N 0 = e₀ := hp.liftPath_zero ..
      by_cases hw : (x : E) ∈ connectedComponentIn (p ⁻¹' S.seam) x'
      · -- the first pieces return to one wall
        obtain ⟨η, hη, hη'⟩ := SeamPaths.exists_path_in_seam hp hmC' hw
          (PathConnectedSpace.somePath (x' : E) x)
        have h : (γ.map continuous_subtype_val).Homotopic
            ((ω.map continuous_subtype_val).trans (η.cast x'.2.symm x.2.symm)) := by
          let PL : Path e₀ (x : E) := ⟨L, hL0, rfl⟩
          let PN : Path e₀ (x' : E) := ⟨N, hN0, rfl⟩
          have h := ((SimplyConnectedSpace.paths_homotopic PL
            (PN.trans (PathConnectedSpace.somePath (x' : E) x))).map ⟨p, hp.continuous⟩).pathCast
              (he₀.symm : (a : X) = p e₀) (x.2.symm : (m : X) = p x)
          have hη'' := (Path.Homotopic.refl (ω.map continuous_subtype_val)).hcomp
            (hη'.pathCast x'.2.symm x.2.symm)
          refine Path.Homotopic.trans ?_ hη''
          convert h using 1 <;> ext t
          · exact (hpL t).symm
          · show _ = p ((PN.trans _) t)
            simp only [Path.trans_apply]
            split_ifs
            exacts [(hpN _).symm, rfl]
        obtain ⟨v, δ, P, hδ, hP, hγq⟩ := S.exists_corner hincl hline hU hflex ha hm γ hγ
          (ω.map continuous_subtype_val) (fun t => ⟨hω t, (ω t).2⟩) (η.cast x'.2.symm x.2.symm)
          (fun t => hη t) h
        rw [hγq, trans_assoc]
        have hv : (v : X) ∈ S.seam := by simpa using hP 0
        have hvT : (v : X) ∈ range S.outer := by simpa using hδ 1
        have hrest := w.prepend (γ := P) fun t => S.seam_subset_half _ (hP t)
        -- the path of the torus from the end of the slide
        let δT : Path (⟨v, hvT⟩ : range S.outer) ⟨a, ha⟩ :=
          ⟨⟨fun t => ⟨δ.symm t, hδ _⟩, by fun_prop⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
        obtain ⟨i, hi⟩ := S.exists_word_outer δT (!s) s (S.seam_subset_half _ hv) (by
          simpa using hω 0)
        have hword := (hi.inclusion hTU).trans (SeamPaths.Word.cons ω hω hm' w')
        refine Slides.trans ⟨δ, hδ, rfl⟩
          (ih n n.lt_succ_self hrest hvT hb hword ?_)
        refine (SeamPaths.map_incl_trans _ _).trans ((congrArg _ hqr).trans ?_)
        refine (congrArg (fun z => Path.Homotopic.Quotient.trans z _)
          (SeamPaths.map_incl_inclusion hTU _)).trans ?_
        rw [hγq, trans_assoc, SeamPaths.map_incl_trans]
        have key : ∀ {x y z : X} (A : Path.Homotopic.Quotient x y)
            (B : Path.Homotopic.Quotient y z) (D : Path.Homotopic.Quotient y x),
            D = A.symm → D.trans (A.trans B) = B := by
          rintro _ _ _ A B _ rfl
          rw [← trans_assoc, symm_trans, refl_trans]
        refine key _ _ _ (Eq.trans ?_ (mk_symm (δ.map (SeamPaths.incl S.glued).continuous)))
        exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => rfl))
      · exfalso
        have hy : hp.monodromy (q'.map (SeamPaths.incl S.glued)) x =
            hp.monodromy (r'.map (SeamPaths.incl U)) x' := by
          have h := congrArg (fun z => hp.monodromy z ⟨e₀, he₀⟩) hqr
          simp only [SeamPaths.map_incl_trans] at h
          exact ((hp.monodromy_trans_apply _ _ _).symm.trans h.symm).trans
            (hp.monodromy_trans_apply _ _ _)
        have hP : IsPreconnected (range L ∪ range N) :=
          (isPreconnected_range L.continuous).union e₀ ⟨0, hL0⟩ ⟨0, hN0⟩
            (isPreconnected_range N.continuous)
        have hPs : range L ∪ range N ⊆ p ⁻¹' S.half s := by
          rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩)
          · show p (L t) ∈ S.half s
            rw [hpL]
            exact hγ t
          · show p (N t) ∈ S.half s
            rw [hpN]
            exact hω t
        exact SeamPaths.not_isPast_both S.isCompact_seam hc hc0 hside hp hmC' hmC hw hP
          (Or.inr ⟨1, rfl⟩) (Or.inl ⟨1, rfl⟩) hPs
          (hy ▸ SeamPaths.isPast_monodromy hp w' x' hbey')
          (SeamPaths.isPast_monodromy hp w x hbey)

include hincl hline hmer hnull hp hsurj hc hc0 hside in
/-- A path of the glued surface between points of the outer torus that is homotopic in the union
into that torus is homotopic in the surface into it. -/
theorem exists_path_homotopic_outer {a b : S.glued} (α : Path a b) (β : Path (a : X) b)
    (hβ : ∀ t, β t ∈ range S.outer) (hαβ : (α.map continuous_subtype_val).Homotopic β) :
    ∃ δ : Path a b, (∀ t, (δ t : X) ∈ range S.outer) ∧ α.Homotopic δ := by
  have ha : (a : X) ∈ range S.outer := by simpa using hβ 0
  have hb : (b : X) ∈ range S.outer := by simpa using hβ 1
  obtain ⟨s, hs⟩ := SeamPaths.mem_or_mem S.half_union (a : X)
  obtain ⟨e, he⟩ := SeamPaths.mem_or_mem S.half_union (b : X)
  obtain ⟨n, hn⟩ := S.exists_word_glued hnull α s e hs he
  let β' : Path (⟨a, ha⟩ : range S.outer) ⟨b, hb⟩ := pathInSet β hβ
  obtain ⟨l, hl⟩ := S.exists_word_outer β' s e hs he
  have himg : (Path.Homotopic.Quotient.mk β').map (SeamPaths.incl (range S.outer)) =
      (Path.Homotopic.Quotient.mk α).map (SeamPaths.incl S.glued) :=
    Path.Homotopic.Quotient.eq.2 hαβ.symm
  obtain ⟨δ, hδ, h⟩ : S.Slides (Path.Homotopic.Quotient.mk α) := by
    by_cases hflex : S.IsFlexible
    · exact S.slides_of_word hincl hline hp hsurj hc hc0 hside
        (U := range S.outer ∪ S.seam) subset_union_left Subset.rfl (fun _ => hflex)
        (fun s a b _ _ α _ β hβ h =>
          ⟨pathInSet β fun t => Or.inr (hβ t), hβ, Path.Homotopic.Quotient.eq.2 h⟩)
        hn ha hb (hl.inclusion subset_union_left)
        ((SeamPaths.map_incl_inclusion _ _).trans himg)
    · exact S.slides_of_word hincl hline hp hsurj hc hc0 hside (U := range S.outer)
        Subset.rfl subset_union_left (fun h => absurd Subset.rfl h)
        (S.exists_path_in_seam_outer hincl hline hmer hflex Subset.rfl Subset.rfl)
        hn ha hb hl himg
  exact ⟨δ, hδ, Path.Homotopic.Quotient.eq.1 h⟩

end Canon.ConnectedSumSurface.SeamedLines

end
