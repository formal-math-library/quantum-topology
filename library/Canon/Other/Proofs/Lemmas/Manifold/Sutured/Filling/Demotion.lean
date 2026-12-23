import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.LocalSide
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.LocalExtremum
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Handles
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Band
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Scaled

/-!
# Fillings of demotions

A filling without the handles at some of the filled sutures is a filling of the demotion: its side
is the piece with the handle regions that are kept, near each point the side of the filling or of
the piece.

## Main results

* `Canon.Sutured.IsFilling.exists_demotion_charts`, `Canon.Sutured.IsFilling.exists_demotion`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Weights of sum one keep a common sign. -/
private theorem sign_combination {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {r : ℝ} (hu : 0 < a → (0 < u ↔ 0 < r) ∧ (u = 0 ↔ r = 0))
    (hv : 0 < b → (0 < v ↔ 0 < r) ∧ (v = 0 ↔ r = 0)) :
    (0 < a * u + b * v ↔ 0 < r) ∧ (a * u + b * v = 0 ↔ r = 0) := by
  rcases ha.eq_or_lt with rfl | ha'
  · simpa [show b = 1 by linarith] using hv (by linarith)
  rcases hb.eq_or_lt with rfl | hb'
  · simpa [show a = 1 by linarith] using hu ha'
  obtain ⟨hu1, hu2⟩ := hu ha'
  obtain ⟨hv1, hv2⟩ := hv hb'
  rcases lt_trichotomy r 0 with hr | hr | hr
  · have hu' : u < 0 := lt_of_le_of_ne (not_lt.1 fun h => hr.not_gt (hu1.1 h))
      fun h => hr.ne (hu2.1 h)
    have hv' : v < 0 := lt_of_le_of_ne (not_lt.1 fun h => hr.not_gt (hv1.1 h))
      fun h => hr.ne (hv2.1 h)
    have := add_neg (mul_neg_of_pos_of_neg ha' hu') (mul_neg_of_pos_of_neg hb' hv')
    exact ⟨iff_of_false this.not_gt hr.not_gt, iff_of_false this.ne hr.ne⟩
  · simp [hu2.2 hr, hv2.2 hr, hr]
  · have := add_pos (mul_pos ha' (hu1.2 hr)) (mul_pos hb' (hv1.2 hr))
    exact ⟨iff_of_true this hr, iff_of_false this.ne' hr.ne'⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [IsManifold (𝓡 3) ∞ M] [T2Space M]
variable {ι : N → M} {γ : ℝ → M} {P P' : Piece N} {Q : Piece M}

/-- A filling gives the filling of a demotion: the piece with the handles that are kept, read in
given charts, with classes outside and on the edge of the filling with its signs. -/
theorem IsFilling.exists_demotion_charts [SigmaCompactSpace M] (hQ : IsFilling ι γ P Q)
    (h : IsDemotion P P') (hI : Q.HasClassOutside) {e : N → ℂ × ℝ → M} {τ : N → ℝ → ℝ}
    (hch : ∀ x ∈ P.filled, IsHandleChart ι γ P Q x (e x) (τ x))
    (hconst : ∀ x ∈ P.filled, ∀ y ∈ connectedComponentIn P.filled x, e y = e x ∧ τ y = τ x)
    (hdisj : ∀ x ∈ P.filled, ∀ y ∈ P.filled, y ∉ connectedComponentIn P.filled x →
      Disjoint (e x '' handleBox) (e y '' handleBox))
    (hcov : ∀ y ∈ Q.side \ ι '' P.side, ∃ x ∈ P.filled, y ∈ e x '' handleBox) :
    ∃ Q' : Piece M, IsFilling ι γ P' Q' ∧
      Q'.side = ι '' P.side ∪ Q.side ∩ ⋃ x ∈ P'.filled, e x '' handleBox ∧
      (∀ z ∈ Q'.side, z ∈ Q.edge →
        (0 < Q'.sign z ↔ 0 < Q.sign z) ∧ (Q'.sign z = 0 ↔ Q.sign z = 0)) ∧
      Q'.HasClassOutside := by
  classical
  obtain ⟨hheq, hseq, hFsub, -⟩ := h
  have hside : P'.side = P.side := by simp [Piece.side, hheq]
  have hedgeP : P'.edge = P.edge := by simp [Piece.edge, hheq]
  have hsut : P'.sutures = P.sutures := by simp [Piece.sutures, hheq, hseq]
  have hcomp : ∀ x ∈ P'.filled,
      connectedComponentIn P'.filled x = connectedComponentIn P.filled x :=
    fun x hx => by rw [Piece.connectedComponentIn_filled hx, hsut,
      Piece.connectedComponentIn_filled (P := P) (hFsub hx)]
  obtain ⟨U, hU, hPU, hιe, hιs, hιd⟩ := hQ.exists_nhds
  have : Nonempty N := ⟨P.isConnected.nonempty.some⟩
  have hinj : InjOn ι U := injOn_iff_injective.2 hιe.injective
  set g := invFunOn ι U
  have hgι : ∀ y ∈ U, g (ι y) = y := fun y hy => hinj.leftInvOn_invFunOn hy
  have hιopen : ∀ O ⊆ U, IsOpen O → IsOpen (ι '' O) := fun O hO hOo => by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [← (map_nhds_and_contMDiffAt_invFunOn hU hιs hinj (hO hy) (hιd y (hO hy))).1]
    exact image_mem_map (hOo.mem_nhds hy)
  have hgs : ∀ y ∈ U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g (ι y) := fun y hy =>
    (map_nhds_and_contMDiffAt_invFunOn hU hιs hinj hy (hιd y hy)).2
  set A := ι '' P.side
  have hAc : IsCompact A := P.isCompact_side.image_of_continuousOn (hιs.continuousOn.mono hPU)
  have hAQ : A ⊆ Q.side := hQ.subset
  -- one chart in each component
  let κ := connectedComponentIn P.filled '' P.filled
  choose f hf hfC using fun i : κ => i.2
  have : Finite κ :=
    (P.finite_sutures_components.subset (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, P.filled_subset hx, Piece.connectedComponentIn_filled (P := P) hx⟩)).to_subtype
  let j : ∀ x ∈ P.filled, κ := fun x hx => ⟨_, mem_image_of_mem _ hx⟩
  have hmem : ∀ x (hx : x ∈ P.filled), x ∈ connectedComponentIn P.filled (f (j x hx)) :=
    fun x hx => (hfC (j x hx)).ge (mem_connectedComponentIn hx)
  have hje : ∀ x (hx : x ∈ P.filled), e x = e (f (j x hx)) ∧ τ x = τ (f (j x hx)) :=
    fun x hx => hconst _ (hf _) x (hmem x hx)
  have hkept : ∀ x (hx : x ∈ P.filled), x ∈ P'.filled ↔ f (j x hx) ∈ P'.filled := fun x hx => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · refine connectedComponentIn_subset P'.filled x ?_
      rw [hcomp x h, ← connectedComponentIn_eq (hmem x hx)]
      exact mem_connectedComponentIn (hf _)
    · refine connectedComponentIn_subset P'.filled (f (j x hx)) ?_
      rw [hcomp _ h]
      exact hmem x hx
  set W : κ → Set M := fun i => e (f i) '' handleBox
  set C : κ → Set M := fun i => (Q.side \ A) ∩ W i
  have hWd : ∀ i l, i ≠ l → Disjoint (W i) (W l) := fun i l hne =>
    hdisj _ (hf i) _ (hf l) fun hm => hne (Subtype.ext (by
      rw [← hfC i, ← hfC l]; exact connectedComponentIn_eq hm))
  have hcov' : ∀ z ∈ Q.side \ A, ∃ i, z ∈ C i := fun z hz => by
    obtain ⟨x, hx, hzx⟩ := hcov z hz
    exact ⟨j x hx, hz, show z ∈ e _ '' handleBox from (hje x hx).1 ▸ hzx⟩
  -- closed handles
  have hZ : ∀ i, ∃ Z : Set (ℂ × ℝ), IsCompact Z ∧ IsPreconnected Z ∧
      Z ⊆ handleBox ∩ {p | ‖p.1‖ ≤ 1} ∧ (∃ p ∈ Z, 1 ≤ ‖p.1‖) ∧
      e (f i) '' Z ⊆ Q.side ∧ C i ⊆ e (f i) '' Z := fun i => by
    obtain ⟨Φ, hΦc, -, hΦ, hΦcov⟩ := (hch _ (hf i)).exists_param
    have h1 : ((1 : ℂ), (0 : ℝ)) ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨mem_closedBall_zero_iff.2 norm_one.le, by norm_num⟩
    refine ⟨_, ((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn hΦc,
      (((convex_closedBall _ _).isPreconnected).prod isPreconnected_Icc).image Φ hΦc,
      image_subset_iff.2 fun q hq => ⟨(hΦ q hq).2.1, ?_⟩,
      ⟨_, mem_image_of_mem Φ h1, by rw [(hΦ _ h1).1, norm_one]⟩, ?_, ?_⟩
    · show ‖(Φ q).1‖ ≤ 1
      rw [(hΦ q hq).1]
      exact mem_closedBall_zero_iff.1 hq.1
    · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ((hch _ (hf i)).mem_filling _ (hΦ q hq).2.1).2 (hΦ q hq).2.2
    · rintro _ ⟨⟨hz, hzA⟩, p, hp, rfl⟩
      exact mem_image_of_mem _ (hΦcov p hp
        (not_le.1 fun h => hzA (((hch _ (hf i)).mem_side p hp).2 h))
        (((hch _ (hf i)).mem_filling p hp).1 hz))
  choose Z hZc hZp hZbox hZ1 hZQ hCZ using hZ
  have hZW : ∀ i, e (f i) '' Z i ⊆ W i := fun i => image_mono fun p hp => (hZbox i hp).1
  have hZi : ∀ i, IsCompact (e (f i) '' Z i) := fun i =>
    (hZc i).image_of_continuousOn ((hch _ (hf i)).continuousOn.mono fun p hp => (hZbox i hp).1)
  set R := ⋃ i : {i : κ // f i ∉ P'.filled}, C i
  set Kset := ⋃ i : {i : κ // f i ∈ P'.filled}, C i
  have hclR : closure R ⊆ ⋃ i : {i : κ // f i ∉ P'.filled}, e (f i) '' Z i :=
    closure_minimal (iUnion_mono fun i => hCZ i)
      (isClosed_iUnion_of_finite fun i => (hZi i).isClosed)
  have hclK : closure Kset ⊆ ⋃ i : {i : κ // f i ∈ P'.filled}, e (f i) '' Z i :=
    closure_minimal (iUnion_mono fun i => hCZ i)
      (isClosed_iUnion_of_finite fun i => (hZi i).isClosed)
  have hKR : Disjoint (closure Kset) (closure R) := by
    refine disjoint_left.2 fun z hzK hzR => ?_
    obtain ⟨⟨i, hi⟩, hzi⟩ := mem_iUnion.1 (hclK hzK)
    obtain ⟨⟨l, hl⟩, hzl⟩ := mem_iUnion.1 (hclR hzR)
    exact disjoint_left.1 (hWd i l fun h => hl (h ▸ hi)) (hZW i hzi) (hZW l hzl)
  have hKA : Disjoint Kset A := disjoint_left.2 fun z hz hzA => by
    obtain ⟨i, hzi⟩ := mem_iUnion.1 hz
    exact hzi.1.2 hzA
  set S := A ∪ Kset
  have hSQ : S ⊆ Q.side := union_subset hAQ (iUnion_subset fun i z hz => hz.1.1)
  have hQS : Q.side ⊆ S ∪ R := fun z hz => by
    by_cases hzA : z ∈ A
    · exact .inl (.inl hzA)
    obtain ⟨i, hzi⟩ := hcov' z ⟨hz, hzA⟩
    by_cases hi : f i ∈ P'.filled
    · exact .inl (.inr (mem_iUnion.2 ⟨⟨i, hi⟩, hzi⟩))
    · exact .inr (mem_iUnion.2 ⟨⟨i, hi⟩, hzi⟩)
  have hZS : ∀ i, f i ∈ P'.filled → e (f i) '' Z i ⊆ S := fun i hi z hz =>
    (em (z ∈ A)).imp id fun hzA => mem_iUnion.2 ⟨⟨i, hi⟩, ⟨hZQ i hz, hzA⟩, hZW i hz⟩
  have hSc : IsCompact S := Q.isCompact_side.of_isClosed_subset
    (closure_subset_iff_isClosed.1 <| by
      rw [closure_union, hAc.isClosed.closure_eq]
      refine union_subset subset_union_left (hclK.trans (iUnion_subset fun i => hZS i i.2))) hSQ
  set VA : Set M := (closure R)ᶜ
  set VB : Set M := ι '' U ∩ (closure Kset)ᶜ
  have hVA : IsOpen VA := isClosed_closure.isOpen_compl
  have hVB : IsOpen VB := (hιopen U subset_rfl hU).inter isClosed_closure.isOpen_compl
  have hVcov : S ⊆ VA ∪ VB := fun z hz => by
    by_cases hzR : z ∈ closure R
    · refine .inr ⟨?_, fun hzK => disjoint_left.1 hKR hzK hzR⟩
      exact image_mono hPU (hz.resolve_right
        fun hzK => disjoint_left.1 hKR (subset_closure hzK) hzR)
    · exact .inl hzR
  have hVAS : ∀ z ∈ VA, (z ∈ Q.side ↔ z ∈ S) := fun z hz =>
    ⟨fun h => (hQS h).resolve_right fun hR => hz (subset_closure hR), fun h => hSQ h⟩
  have hVBS : ∀ z ∈ VB, (0 ≤ P.height (g z) ↔ z ∈ S) := by
    rintro _ ⟨⟨y, hy, rfl⟩, hyK⟩
    rw [hgι y hy]
    refine ⟨fun h => .inl (mem_image_of_mem ι h), fun h => ?_⟩
    obtain ⟨a, ha, hay⟩ := h.resolve_right fun hzK => hyK (subset_closure hzK)
    exact hinj (hPU ha) hy hay ▸ ha
  have hPg : ∀ y ∈ U, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (P.height ∘ g) (ι y) := fun y hy =>
    P.isCompactSide.contMDiff.contMDiffAt.comp _ (hgs y hy)
  -- the differential of a function read through the map, at an image point
  have hpull : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : N → V} {y : N}, y ∈ U →
      ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ F → mfderiv (𝓡 3) 𝓘(ℝ, V) F y =
        (mfderiv (𝓡 3) 𝓘(ℝ, V) (F ∘ g) (ι y)).comp (mfderiv (𝓡 3) (𝓡 3) ι y) := by
    intro V _ _ F y hy hF
    have hev : F =ᶠ[𝓝 y] (F ∘ g) ∘ ι := by
      filter_upwards [hU.mem_nhds hy] with w hw
      simp [hgι w hw]
    rw [hev.mfderiv_eq]
    exact mfderiv_comp y ((hF.contMDiffAt.comp _ (hgs y hy)).mdifferentiableAt (by simp))
      ((hιs.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
  have hPreg : ∀ y ∈ U, P.height y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.height ∘ g) (ι y) ≠ 0 :=
    fun y hy h0 hd => P.isCompactSide.regular y h0 (by
      rw [hpull hy P.isCompactSide.contMDiff, hd]
      exact ContinuousLinearMap.zero_comp _)
  obtain ⟨ht, hht, hhS⟩ := Chartwise.exists_isCompactSide_of_locally hSc fun z hz => by
    rcases hVcov hz with hzA | hzB
    · exact ⟨VA, Q.height, hVA, hzA, Q.isCompactSide.contMDiff.contMDiffOn, hVAS,
        fun w _ hw => Q.isCompactSide.regular w hw⟩
    · refine ⟨VB, P.height ∘ g, hVB, hzB, ?_, hVBS, ?_⟩
      · rintro _ ⟨⟨y, hy, rfl⟩, -⟩
        exact (hPg y hy).contMDiffWithinAt
      · rintro _ ⟨⟨y, hy, rfl⟩, -⟩ h0
        exact hPreg y hy (by simpa [hgι y hy] using h0)
  have hmemS : ∀ {z}, 0 ≤ ht z ↔ z ∈ S := fun {z} => Set.ext_iff.1 hhS z
  have hQ0 : ∀ z ∈ S, Q.height z = 0 → ht z = 0 := fun z hz h0 => by
    refine ((hmemS.2 hz).eq_of_not_lt fun hpos => Q.isCompactSide.regular z h0 ?_).symm
    have hmin : IsLocalMin Q.height z := by
      filter_upwards [hht.isOpen_pos.mem_nhds hpos] with w hw
      exact h0 ▸ hSQ (hmemS.1 (le_of_lt hw))
    exact hmin.mfderiv_eq_zero
  have hA0 : ∀ z ∈ VA, ht z = 0 → Q.height z = 0 := fun z hz h0 => by
    have hzQ : z ∈ Q.side := hSQ (hmemS.1 h0.ge)
    refine (hzQ.eq_of_not_lt fun hpos => hht.regular z h0 ?_).symm
    have hmin : IsLocalMin ht z := by
      filter_upwards [(Q.isCompactSide.isOpen_pos).mem_nhds hpos, hVA.mem_nhds hz] with w hw hw'
      exact h0 ▸ hmemS.2 ((hVAS w hw').1 (show 0 ≤ Q.height w from le_of_lt hw))
    exact hmin.mfderiv_eq_zero
  have hB0 : ∀ y ∈ U, ι y ∈ VB → (ht (ι y) = 0 ↔ P.height y = 0) := fun y hy hyB => by
    have hgy : g (ι y) = y := hgι y hy
    constructor
    · intro h0
      have hyP : 0 ≤ P.height y := by
        simpa [hgy] using (hVBS _ hyB).2 (hmemS.1 h0.ge)
      refine (hyP.eq_of_not_lt fun hpos => hht.regular _ h0 ?_).symm
      have hmin : IsLocalMin ht (ι y) := by
        filter_upwards [(hιopen (U ∩ {w | 0 < P.height w}) inter_subset_left
          (hU.inter P.isCompactSide.isOpen_pos)).mem_nhds ⟨y, ⟨hy, hpos⟩, rfl⟩]
        rintro _ ⟨w, ⟨-, hw⟩, rfl⟩
        exact h0 ▸ hmemS.2 (.inl ⟨w, (show 0 < P.height w from hw).le, rfl⟩)
      exact hmin.mfderiv_eq_zero
    · intro h0
      refine ((hmemS.2 (.inl ⟨y, h0.ge, rfl⟩)).eq_of_not_lt fun hpos =>
        hPreg y hy h0 ?_).symm
      have hmin : IsLocalMin (P.height ∘ g) (ι y) := by
        filter_upwards [hht.isOpen_pos.mem_nhds hpos, hVB.mem_nhds hyB] with w hw hw'
        simpa [hgy, h0] using (hVBS w hw').2 (hmemS.1 (le_of_lt hw))
      exact hmin.mfderiv_eq_zero
  -- the sutures that stay
  set F₀ := P.sutures \ P'.filled
  have hF₀ : IsCompact F₀ := by
    refine P.isCompact_sutures.of_isClosed_subset ?_ sdiff_subset
    have : F₀ = ⋃₀ (connectedComponentIn P.sutures '' F₀) := Set.ext fun x =>
      ⟨fun hx => ⟨_, mem_image_of_mem _ hx, mem_connectedComponentIn hx.1⟩, by
        rintro ⟨_, ⟨y, hy, rfl⟩, hx⟩
        refine ⟨connectedComponentIn_subset _ _ hx, fun hxF => hy.2 (P'.filled_components x hxF ?_)⟩
        show y ∈ connectedComponentIn P'.sutures x
        rw [hsut, ← connectedComponentIn_eq hx]
        exact mem_connectedComponentIn hy.1⟩
    rw [this, sUnion_eq_biUnion]
    refine (P.finite_sutures_components.subset ?_).isClosed_biUnion ?_
    · rintro _ ⟨y, hy, rfl⟩; exact ⟨y, hy.1, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      rw [connectedComponentIn_eq_image hy.1]
      have := isCompact_iff_compactSpace.1 P.isCompact_sutures
      exact ((isClosed_connectedComponent).isCompact.image continuous_subtype_val).isClosed
  set S₀ := ι '' F₀
  have hF₀U : F₀ ⊆ U := fun y hy => hPU (show 0 ≤ P.height y from hy.1.1.ge)
  have hS₀B : S₀ ⊆ VB := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨mem_image_of_mem ι (hF₀U hy), fun hyK => ?_⟩
    obtain ⟨⟨i, hi⟩, p, hp, hpy⟩ := mem_iUnion.1 (hclK hyK)
    obtain ⟨hpb, hp1⟩ := hZbox i hp
    have h := hch _ (hf i)
    have ht0 : p.2 = 0 := (h.sign_edge p hpb y hy.1.1 hpy.symm).2.1 hy.1.2
    have hn : ‖p.1‖ = 1 :=
      le_antisymm hp1 ((h.mem_side p hpb).1 (hpy.symm ▸ mem_image_of_mem ι hy.1.1.ge))
    obtain ⟨a, ha, hay⟩ := h.circle.le
      (mem_image_of_mem (e (f i)) ⟨mem_sphere_zero_iff_norm.2 hn, ht0⟩)
    obtain rfl := hinj (hPU (P.filled_subset (connectedComponentIn_subset _ _ ha)).1.ge) (hF₀U hy)
      (hay.trans hpy)
    exact hy.2 (connectedComponentIn_subset P'.filled (f i) (hcomp _ hi ▸ ha))
  have hS₀c : IsClosed S₀ :=
    (hF₀.image_of_continuousOn (hιs.continuousOn.mono hF₀U)).isClosed
  -- the suture function
  let W : Fin 3 → Set M := ![VA \ S₀, VB, Sᶜ]
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 3) isClosed_univ W (fun i => by
      fin_cases i
      exacts [hVA.sdiff hS₀c, hVB, hSc.isClosed.isOpen_compl]) fun z _ => mem_iUnion.2 (by
      by_cases hzS : z ∈ S
      · by_cases hzB : z ∈ VB
        · exact ⟨1, hzB⟩
        · exact ⟨0, (hVcov hzS).resolve_right hzB, fun h => hzB (hS₀B h)⟩
      · exact ⟨2, hzS⟩)
  let σ : Fin 3 → M → ℝ := ![Q.sign, P.sign ∘ g, fun _ => 1]
  set s : M → ℝ := fun z => ∑ i, ρ i z * σ i z
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s := by
    refine contMDiff_finsetSum fun i _ => ?_
    refine (ρ.contMDiff_smul (i := i) (g := σ i) fun z hz => ?_).congr fun z => by simp
    fin_cases i
    · exact Q.contMDiff_sign.contMDiffAt
    · obtain ⟨y, hy, rfl⟩ := ((hρ 1 hz : z ∈ VB)).1
      exact P.contMDiff_sign.contMDiffAt.comp _ (hgs y hy)
    · exact contMDiffAt_const
  have hρW : ∀ i z, ρ i z ≠ 0 → z ∈ W i := fun i z hz => hρ i (subset_closure hz)
  have hρsum : ∀ z, ρ 0 z + ρ 1 z + ρ 2 z = 1 := fun z => by
    have := ρ.sum_eq_one (mem_univ z)
    rwa [finsum_eq_sum_of_fintype, Fin.sum_univ_three] at this
  -- on the edge the sign is that of the piece or of the filling
  have hsign : ∀ z ∈ S, ht z = 0 → ∀ r : ℝ,
      (z ∈ VA → (0 < Q.sign z ↔ 0 < r) ∧ (Q.sign z = 0 ↔ r = 0)) →
      (z ∈ VB → (0 < P.sign (g z) ↔ 0 < r) ∧ (P.sign (g z) = 0 ↔ r = 0)) →
        (0 < s z ↔ 0 < r) ∧ (s z = 0 ↔ r = 0) := fun z hz _ r h1 h2 => by
    have h2z : ρ 2 z = 0 := by
      by_contra hne
      exact hρW 2 z hne hz
    have := hρsum z
    simp only [s, Fin.sum_univ_three, h2z, σ, zero_mul, add_zero]
    exact sign_combination (ρ.nonneg 0 z) (ρ.nonneg 1 z) (by linarith)
      (fun h => h1 (hρW 0 z h.ne').1) fun h => h2 (hρW 1 z h.ne')
  have hagree : ∀ z, z ∈ VA → ∀ y ∈ U, ι y = z → z ∈ VB → ht z = 0 →
      (0 < P.sign y ↔ 0 < Q.sign z) ∧ (P.sign y = 0 ↔ Q.sign z = 0) := by
    rintro z hzA y hy rfl hzB h0
    exact hQ.sign y ((hB0 y hy hzB).1 h0) (hA0 _ hzA h0)
  -- on the edge of the filling, the sign of the filling
  have hsignQ : ∀ z ∈ S, Q.height z = 0 → (0 < s z ↔ 0 < Q.sign z) ∧ (s z = 0 ↔ Q.sign z = 0) :=
    fun z hz h0 => hsign z hz (hQ0 z hz h0) _ (fun _ => ⟨Iff.rfl, Iff.rfl⟩) fun hzB => by
      obtain ⟨y, hy, rfl⟩ := hzB.1
      rw [hgι y hy]
      exact hQ.sign y ((hB0 y hy hzB).1 (hQ0 _ hz h0)) h0
  -- in the piece, its sign
  have hsignP : ∀ y ∈ U, ι y ∈ VB → ht (ι y) = 0 →
      (0 < s (ι y) ↔ 0 < P.sign y) ∧ (s (ι y) = 0 ↔ P.sign y = 0) := fun y hy hyB h0 =>
    hsign _ (hmemS.1 h0.ge) h0 _ (fun hA => by
      obtain ⟨h1, h2⟩ := hagree _ hA y hy rfl hyB h0
      exact ⟨h1.symm, h2.symm⟩) fun _ => by rw [hgι y hy]; exact ⟨Iff.rfl, Iff.rfl⟩
  -- a filled suture is inside the filling
  have hinner : ∀ y ∈ P.filled, Q.height (ι y) ≠ 0 := fun y hy h0 => by
    have h := hch y hy
    obtain ⟨⟨w, t⟩, ⟨hw, ht⟩, he⟩ := h.circle.ge (mem_image_of_mem ι (mem_connectedComponentIn hy))
    rw [mem_singleton_iff] at ht
    subst ht
    have hp : (w, (0 : ℝ)) ∈ handleBox := ⟨sphere_subset_ball one_lt_two hw, by norm_num⟩
    exact (h.pos _ ⟨sphere_subset_closedBall hw, by norm_num⟩).ne'
      ((h.mem_edge_iff hp).1 (show Q.height (e y (w, 0)) = 0 from he ▸ h0))
  have hzeros : ∀ z, ht z = 0 → s z = 0 → z ∈ S₀ := fun z h0 hs0 => by
    have hzS : z ∈ S := hmemS.1 h0.ge
    by_cases hzB : z ∈ VB
    · obtain ⟨y, hy, rfl⟩ := hzB.1
      have hyF : y ∈ P.sutures :=
        ⟨(hB0 y hy hzB).1 h0, ((hsignP y hy hzB h0).2).1 hs0⟩
      refine ⟨y, ⟨hyF, fun hy' => hzB.2 ?_⟩, rfl⟩
      by_contra hyK
      have hyA : ι y ∈ VA := fun hR => by
        obtain ⟨⟨l, hl⟩, hyl⟩ := mem_iUnion.1 (hclR hR)
        have hyy := hmem y (hFsub hy')
        by_cases hli : l = j y (hFsub hy')
        · exact hl (hli ▸ (hkept y (hFsub hy')).1 hy')
        obtain ⟨q, hq, hqy⟩ := (hch _ (hf _)).circle.ge (mem_image_of_mem ι hyy)
        exact disjoint_left.1 (hWd l _ hli) (hZW l hyl)
          ⟨q, ⟨sphere_subset_ball one_lt_two hq.1, by rw [mem_singleton_iff.1 hq.2]; norm_num⟩, hqy⟩
      exact hinner y (hFsub hy') (hA0 _ hyA h0)
    · have hzA := (hVcov hzS).resolve_right hzB
      have hzQ := hA0 z hzA h0
      have hQs := ((hsignQ z hzS hzQ).2).1 hs0
      rcases hzS with ⟨y, hy, rfl⟩ | hzK
      · have hy0 : y ∈ P.edge := (hy.eq_of_not_lt fun hpos => Q.isCompactSide.regular _ hzQ
          (IsLocalMin.mfderiv_eq_zero (by
            filter_upwards [(hιopen (U ∩ {w | 0 < P.height w}) inter_subset_left
              (hU.inter P.isCompactSide.isOpen_pos)).mem_nhds ⟨y, ⟨hPU hy, hpos⟩, rfl⟩]
            rintro _ ⟨w, ⟨-, hw⟩, rfl⟩
            rw [hzQ]
            exact hAQ (mem_image_of_mem ι (show 0 ≤ P.height w from le_of_lt hw))))).symm
        exact ⟨y, ⟨⟨hy0, ((hQ.sign y hy0 hzQ).2).2 hQs⟩,
          fun hy' => hinner y (hFsub hy') hzQ⟩, rfl⟩
      · obtain ⟨⟨i, hi⟩, ⟨-, hzA'⟩, p, hp, rfl⟩ := mem_iUnion.1 hzK
        have h := hch _ (hf i)
        exact absurd hQs (h.sign_cap p hp (not_le.1 fun h1 => hzA' ((h.mem_side p hp).2 h1))
          ((h.mem_edge_iff hp).1 hzQ)).2
  have htr : ∀ z, ht z = 0 → s z = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun w => (ht w, s w)) z) := fun z h0 hs0 => by
    obtain ⟨y, hyF, rfl⟩ := hzeros z h0 hs0
    have hy : y ∈ U := hF₀U hyF
    have hsev : s =ᶠ[𝓝 (ι y)] P.sign ∘ g := by
      have h02 : ∀ i, i ≠ 1 → ι y ∉ tsupport (ρ i) := fun i hi hmem => by
        have hW := hρ i hmem
        fin_cases i
        · exact hW.2 (mem_image_of_mem ι hyF)
        · exact hi rfl
        · exact hW (.inl ⟨y, hyF.1.1.ge, rfl⟩)
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 (h02 0 (by decide)),
        notMem_tsupport_iff_eventuallyEq.1 (h02 2 (by decide))] with w hw0 hw2
      simp only [Pi.zero_apply] at hw0 hw2
      have := hρsum w
      simp [s, Fin.sum_univ_three, hw0, hw2, show ρ 1 w = 1 by linarith, σ]
    have hmd := (hPg y hy).mdifferentiableAt (by simp)
    have hpair : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun w => ((P.height ∘ g) w, s w))
        (ι y)) := by
      have hev : (fun w => ((P.height ∘ g) w, s w)) =ᶠ[𝓝 (ι y)]
          (fun w => (P.height w, P.sign w)) ∘ g := by
        filter_upwards [hsev] with w hw
        simp [hw]
      rw [hev.mfderiv_eq]
      have := P.transverse y hyF.1.1 (by rw [hyF.1.2, abs_zero]; exact zero_le_one)
      rw [hpull hy (P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign)] at this
      exact Surjective.of_comp this
    refine Chartwise.surjective_mfderiv_prod_of_side hmd ((hht.contMDiff _).mdifferentiableAt
      (by simp)) ((hs _).mdifferentiableAt (by simp)) (by simp [hgι y hy, hyF.1.1]) h0
      (hPreg y hy hyF.1.1) (hht.regular _ h0) ?_ hpair
    filter_upwards [hVB.mem_nhds (hS₀B (mem_image_of_mem ι hyF))] with w hw h'
    exact hmemS.2 ((hVBS w hw).1 h')
  -- the side is connected
  have hAconn : IsPreconnected A :=
    P.isConnected.isPreconnected.image ι (hιs.continuousOn.mono hPU)
  obtain ⟨a₀, ha₀⟩ := P.isConnected.nonempty
  have hconn : IsConnected {z | 0 ≤ ht z} := by
    rw [hhS]
    refine ⟨⟨ι a₀, .inl (mem_image_of_mem ι ha₀)⟩,
      isPreconnected_of_forall (ι a₀) fun z hz => ?_⟩
    rcases hz with hz | hz
    · exact ⟨A, subset_union_left, mem_image_of_mem ι ha₀, hz, hAconn⟩
    obtain ⟨⟨i, hi⟩, hzi⟩ := mem_iUnion.1 hz
    obtain ⟨p, hp, hp1⟩ := hZ1 i
    exact ⟨A ∪ e (f i) '' Z i, union_subset subset_union_left (hZS i hi),
      .inl (mem_image_of_mem ι ha₀), .inr (hCZ i hzi),
      hAconn.union (e (f i) p) (((hch _ (hf i)).mem_side p (hZbox i hp).1).2 hp1)
        (mem_image_of_mem _ hp)
        ((hZp i).image _ ((hch _ (hf i)).continuousOn.mono fun q hq => (hZbox i hq).1))⟩
  obtain ⟨Q', a, ha, hQh, hQsg, hQf⟩ := exists_piece_of_transverse hht hconn hs htr
  have hQside : Q'.side = S := by rw [← hhS]; simp [Piece.side, hQh]
  have hQedge : ∀ {z}, z ∈ Q'.edge ↔ ht z = 0 := fun {z} => by simp [Piece.edge, hQh]
  have hQsign : ∀ z, (0 < Q'.sign z ↔ 0 < s z) ∧ (Q'.sign z = 0 ↔ s z = 0) := fun z => by
    rw [hQsg]; exact ⟨mul_pos_iff_of_pos_left ha, mul_eq_zero_iff_left ha.ne'⟩
  have hA' : ι '' P'.side = A := by rw [hside]
  refine ⟨Q', ⟨hQf, hQ.continuous_core, hQ.periodic_core, fun r => hA' ▸ hQ.core_notMem r,
    ⟨U, hU, hside ▸ hPU, hιe, hιs, hιd⟩, hA'.trans_subset (hQside ▸ subset_union_left),
    ⟨e, τ, fun x hx => ?_, fun x hx y hy => hconst x (hFsub hx) y (hcomp x hx ▸ hy),
      fun x hx y hy hne => hdisj x (hFsub hx) y (hFsub hy) (hcomp x hx ▸ hne), fun y hy => ?_⟩, ?_⟩,
    ?_, fun z hz hz0 => ?_, ?_⟩
  · have H := hch x (hFsub hx)
    refine ⟨H.contMDiffOn, H.isOpenEmbedding, H.bijective, by rw [hcomp x hx]; exact H.circle,
      fun p hp => hA'.symm ▸ H.mem_side p hp,
      fun p hp y hy => hseq ▸ H.sign_edge p hp y (hedgeP ▸ hy), H.axis, H.core,
      H.isHandleProfile, fun p hp => ?_, fun p hp hp1 hK => ?_⟩
    · rw [hQside]
      refine ⟨fun h => (H.mem_filling p hp).1 (hSQ h), fun h => ?_⟩
      have hz := (H.mem_filling p hp).2 h
      exact (em (e x p ∈ A)).imp id fun hzA => mem_iUnion.2
        ⟨⟨j x (hFsub hx), (hkept x (hFsub hx)).1 hx⟩, ⟨hz, hzA⟩,
          show e x p ∈ e (f _) '' handleBox from (hje x (hFsub hx)).1 ▸ mem_image_of_mem _ hp⟩
    · obtain ⟨h1, h2⟩ := H.sign_cap p hp hp1 hK
      have hQ' : Q.height (e x p) = 0 := (H.mem_edge_iff hp).2 hK
      have hS' : e x p ∈ S := by
        refine .inr (mem_iUnion.2 ⟨⟨j x (hFsub hx), (hkept x (hFsub hx)).1 hx⟩,
          ⟨hQ'.ge, fun hA => hp1.not_ge ((H.mem_side p hp).1 hA)⟩, ?_⟩)
        exact (hje x (hFsub hx)).1 ▸ mem_image_of_mem _ hp
      obtain ⟨h3, h4⟩ := hsignQ _ hS' hQ'
      exact ⟨((hQsign _).1.trans h3).trans h1, fun h => h2 (h4.1 ((hQsign _).2.1 h))⟩
  · rw [hA', hQside] at hy
    obtain ⟨⟨i, hi⟩, -, hyi⟩ := mem_iUnion.1 (hy.1.resolve_left hy.2)
    exact ⟨f i, hi, hyi⟩
  · rw [hedgeP, hseq]
    intro a ha hae
    have ha0 : ht (ι a) = 0 := hQedge.1 hae
    have key : (0 < P.sign a ↔ 0 < s (ι a)) ∧ (P.sign a = 0 ↔ s (ι a) = 0) := by
      by_cases haB : ι a ∈ VB
      · exact ⟨(hsignP a (hPU ha.ge) haB ha0).1.symm, (hsignP a (hPU ha.ge) haB ha0).2.symm⟩
      · have haA := (hVcov (hmemS.1 ha0.ge)).resolve_right haB
        obtain ⟨h1, h2⟩ := hQ.sign a ha (hA0 _ haA ha0)
        obtain ⟨h3, h4⟩ := hsignQ _ (hmemS.1 ha0.ge) (hA0 _ haA ha0)
        exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
    exact ⟨key.1.trans (hQsign _).1.symm, key.2.trans (hQsign _).2.symm⟩
  · rw [hQside]
    refine Subset.antisymm (union_subset subset_union_left fun z hz => ?_)
      (union_subset subset_union_left fun z hz => ?_)
    · obtain ⟨⟨i, hi⟩, ⟨hzQ, -⟩, hzi⟩ := mem_iUnion.1 hz
      exact .inr ⟨hzQ, mem_iUnion₂.2 ⟨f i, hi, hzi⟩⟩
    · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hz.2
      exact (em (z ∈ A)).imp id fun hzA => mem_iUnion.2
        ⟨⟨j x (hFsub hx), (hkept x (hFsub hx)).1 hx⟩, ⟨hz.1, hzA⟩,
          show z ∈ e (f _) '' handleBox from (hje x (hFsub hx)).1 ▸ hzx⟩
  · have h := hsignQ z (hQside ▸ hz) hz0
    exact ⟨(hQsign z).1.trans h.1, (hQsign z).2.trans h.2⟩
  · refine hI.mono (fun z hz => ?_) fun y hy hy' => .inl ?_
    · rw [mem_ofPred_eq, hQh] at hz
      have hzS : z ∈ S := hmemS.1 (le_of_lt hz)
      exact (show 0 ≤ Q.height z from hSQ hzS).lt_of_ne' fun h0 => hz.ne' (hQ0 z hzS h0)
    rw [hQh] at hy'
    have hyR : y ∈ closure R := by
      by_contra hyA
      have hyS : y ∈ S := (hVAS y hyA).1 (show 0 ≤ Q.height y from hy.le)
      exact hy.ne' (hA0 y hyA (hy'.antisymm (hmemS.2 hyS)))
    obtain ⟨⟨i, hi⟩, p, hp, rfl⟩ := mem_iUnion.1 (hclR hyR)
    have h := hch _ (hf i)
    set T := e (f i) '' (closedBall 0 1 ×ˢ Ioo (-2) 2)
    have hbox : closedBall (0 : ℂ) 1 ×ˢ Ioo (-2 : ℝ) 2 ⊆ handleBox :=
      prod_mono_left (closedBall_subset_ball one_lt_two)
    have hT : T ⊆ {z | Q'.height z ≤ 0} := by
      rintro _ ⟨q, hq, rfl⟩
      show Q'.height _ ≤ 0
      refine not_lt.1 fun hpos => ?_
      rw [hQh] at hpos
      have hlim : q ∈ closure (ball (0 : ℂ) 1 ×ˢ Ioo (-2 : ℝ) 2) := by
        rw [closure_prod_eq, closure_ball (0 : ℂ) one_ne_zero]
        exact ⟨hq.1, subset_closure hq.2⟩
      obtain ⟨q', hq', hq'b⟩ := mem_closure_iff_nhds.1 hlim _ ((h.continuousOn.continuousAt
        ((isOpen_ball.prod isOpen_Ioo).mem_nhds (hbox hq))).preimage_mem_nhds
          (hht.isOpen_pos.mem_nhds hpos))
      have hb : q' ∈ handleBox := hbox (prod_mono_left ball_subset_closedBall hq'b)
      rcases hmemS.1 (le_of_lt hq') with hA | hK
      · exact (mem_ball_zero_iff.1 hq'b.1).not_ge ((h.mem_side q' hb).1 hA)
      · obtain ⟨⟨l, hl⟩, -, hql⟩ := mem_iUnion.1 hK
        exact disjoint_left.1 (hWd i l fun h => hi (h ▸ hl)) (mem_image_of_mem _ hb) hql
    have hTconn : IsPreconnected T :=
      ((convex_closedBall (0 : ℂ) 1).isPreconnected.prod isPreconnected_Ioo).image _
        (h.continuousOn.mono hbox)
    obtain ⟨a, -, b, hb2, hab⟩ := h.isHandleProfile.exists_ends
    obtain ⟨t, htb, ht2⟩ := exists_between (max_lt hb2.2 two_pos)
    have hq : ((0 : ℂ), t) ∈ closedBall (0 : ℂ) 1 ×ˢ Ioo (-2 : ℝ) 2 :=
      ⟨mem_closedBall_self zero_le_one, by linarith [le_max_right b (0 : ℝ)], ht2⟩
    refine ⟨e (f i) (0, t), hTconn.subset_connectedComponentIn
      (mem_image_of_mem _ ⟨mem_closedBall_zero_iff.2 (hZbox i hp).2, (hZbox i hp).1.2⟩) hT
      (mem_image_of_mem _ hq), show Q.height _ ≤ 0 from not_lt.1 fun hpos => ?_⟩
    have hK : handleHeight (τ (f i)) ((0 : ℂ), t) < 0 := by
      rw [handleHeight, (hab t (hbox hq).2).2 (.inr ((le_max_left b 0).trans htb.le)), norm_zero]
      norm_num
    exact hK.not_ge ((h.mem_filling _ (hbox hq)).1 (show 0 ≤ Q.height _ from hpos.le))

/-- A filling gives fillings with fewer handles, inside it and with classes outside. -/
theorem IsFilling.exists_demotion [SigmaCompactSpace M] (hQ : IsFilling ι γ P Q)
    (h : IsDemotion P P') (hI : Q.HasClassOutside) :
    ∃ Q' : Piece M, IsFilling ι γ P' Q' ∧ Q'.side ⊆ Q.side ∧ Q'.HasClassOutside := by
  obtain ⟨e, τ, hch, hconst, hdisj, hcov⟩ := hQ.exists_charts
  obtain ⟨Q', hQ', hside, -, hI'⟩ := hQ.exists_demotion_charts h hI hch hconst hdisj hcov
  exact ⟨Q', hQ', hside.trans_subset (union_subset hQ.subset inter_subset_left), hI'⟩

end Canon.Sutured

end
