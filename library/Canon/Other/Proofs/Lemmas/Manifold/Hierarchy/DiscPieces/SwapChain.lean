import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.EdgeSurface
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.Swap
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.Tree

/-!
# A disc swap in a chain of stages

A disc swap on one stage of a chain, away from the edges of the others, gives a chain: the region
misses the other edges, so the stage gains or loses a cell inside the stage before and outside the
one after, its edge stays homeomorphic, and the map to the circle is carried along where the stage
grows.

## Main results

* `Canon.Chartwise.IsDiscSwap.sign_iff`
* `Canon.Chartwise.IsStageChain.exists_swap`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N]

/-- Multiplying by a sign keeps a function regular. -/
theorem mfderiv_sign_mul_ne_zero {f : N → ℝ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hf : ∀ x, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) {x : N} (hx : σ * f x = 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => σ * f y) x ≠ 0 := by
  rcases hσ with rfl | rfl
  · rw [one_mul] at hx
    rw [show (fun y => (1 : ℝ) * f y) = f from funext fun y => one_mul _]
    exact hf x hx
  · rw [neg_one_mul, neg_eq_zero] at hx
    rw [show (fun y => (-1 : ℝ) * f y) = fun y => -f y from funext fun y => neg_one_mul _]
    intro h
    refine hf x hx ?_
    rw [show (fun y => -f y) = -f from rfl, mfderiv_neg] at h
    exact ContinuousLinearMap.ext fun v => neg_eq_zero.1 (DFunLike.congr_fun h v :)

/-- A map bijective and continuous on a compact set carries components to components. -/
theorem nonempty_homeomorph_connectedComponentIn {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {ρ : X → Y} {S : Set X} {T : Set Y} (hS : IsCompact S)
    (hρ : ContinuousOn ρ S) (hb : BijOn ρ S T) {x : X} (hx : x ∈ S) :
    Nonempty (connectedComponentIn S x ≃ₜ connectedComponentIn T (ρ x)) := by
  have : Nonempty X := ⟨x⟩
  set C := connectedComponentIn S x
  have hCS : C ⊆ S := connectedComponentIn_subset _ _
  have himg : ρ '' C = connectedComponentIn T (ρ x) := by
    refine Subset.antisymm ((isPreconnected_connectedComponentIn.image ρ (hρ.mono hCS))
      |>.subset_connectedComponentIn (mem_image_of_mem ρ (mem_connectedComponentIn hx))
        ((image_mono hCS).trans hb.image_eq.subset)) fun y hy => ?_
    have hyT : y ∈ T := connectedComponentIn_subset _ _ hy
    have hinv := (continuousOn_invFunOn hS hρ hb.injOn).mono
      ((connectedComponentIn_subset T (ρ x)).trans hb.image_eq.superset)
    refine ⟨invFunOn ρ S y, ?_, invFunOn_eq (hb.surjOn hyT)⟩
    refine (isPreconnected_connectedComponentIn.image _ hinv).subset_connectedComponentIn
      (x := x) ⟨ρ x, mem_connectedComponentIn (hb.mapsTo hx),
        hb.injOn.leftInvOn_invFunOn hx⟩ ?_ (mem_image_of_mem _ hy)
    rintro _ ⟨z, hz, rfl⟩
    exact invFunOn_mem (hb.surjOn (connectedComponentIn_subset _ _ hz))
  have : CompactSpace C := isCompact_iff_compactSpace.1 <| hS.of_isClosed_subset
    (closure_subset_iff_isClosed.1 (isPreconnected_connectedComponentIn.closure
      |>.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hx))
        (closure_minimal hCS hS.isClosed))) hCS
  have he : IsEmbedding fun z : C => ρ z :=
    ((hρ.comp_continuous continuous_subtype_val fun z => hCS z.2).isClosedEmbedding
      fun a b h => Subtype.ext (hb.injOn (hCS a.2) (hCS b.2) h)).isEmbedding
  exact ⟨he.toHomeomorph.trans (Homeomorph.setCongr ((range_comp ρ Subtype.val).trans
    (by rw [Subtype.range_coe, himg])))⟩

/-- Off the region the signs of a swapped function times its sign are those of the old one. -/
theorem IsDiscSwap.sign_iff {O : Set N} {f f' : N → ℝ}
    {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ s σ : ℝ} {R : Set N}
    (hS : IsDiscSwap O (fun x => σ * f x) e τ s f' R)
    (hσ : σ = 1 ∨ σ = -1) {x : N} (hx : x ∉ R) :
    (0 < σ * f' x ↔ 0 < f x) ∧ (σ * f' x = 0 ↔ f x = 0) := by
  have h1 := hS.pos_iff x hx
  have h2 := hS.eq_zero_iff x hx
  rcases hσ with rfl | rfl
  · simp only [one_mul] at h1 h2 ⊢
    exact ⟨h1, h2⟩
  · simp only [neg_mul, one_mul, neg_eq_zero, Left.neg_pos_iff] at h1 h2 ⊢
    refine ⟨⟨fun hp => ?_, fun hp => ?_⟩, h2⟩
    · exact lt_of_le_of_ne (not_lt.1 fun h' => hp.not_gt (h1.2 h'))
        fun h' => hp.ne (h2.2 h'.symm)
    · exact lt_of_le_of_ne (not_lt.1 fun h' => hp.not_gt (h1.1 h'))
        fun h' => hp.ne' (h2.1 h')

variable [T2Space N] [IsManifold (𝓡 3) ∞ N] {O : Set N} {h : ℕ → N → ℝ} {g : ℕ → N → Circle}
  {n j : ℕ} {σ τ : ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N}

namespace IsStageChain

/-- The region of a disc swap misses the other edges. -/
theorem disjoint_region (hc : IsStageChain O h g n) (hj : j ≤ n) {s : ℝ} {f' : N → ℝ}
    {R : Set N} (hσ : σ ≠ 0) (hS : IsDiscSwap O (fun x => σ * h j x) e τ s f' R)
    (hsub : slab τ ⊆ e.source) {i : ℕ} (hi : i ≤ n) (hij : i ≠ j)
    (hother : Disjoint e.target {x | h i x = 0}) : Disjoint R {x | h i x = 0} := by
  refine disjoint_left.2 fun x hxR hx => ?_
  obtain ⟨c, hcc, hci, hcO, hcell⟩ := hS.exists_cell
  have hsubi : connectedComponentIn {y | h i y = 0} x ⊆ {y | h i y = 0} :=
    connectedComponentIn_subset _ _
  refine hc.not_component_subset_cell hi hx (isCompact_closedBall (0 : E3) 1)
    (convex_closedBall 0 1) hcc hci hcO (hcell _ isPreconnected_connectedComponentIn
      ⟨x, mem_connectedComponentIn hx, hxR⟩ (disjoint_left.2 fun y hy hy' => ?_)
      (hother.symm.mono hsubi ?_))
  · have hy0 : h j y = 0 := (mul_eq_zero.1 hy').resolve_left hσ
    rcases lt_or_gt_of_ne hij with hl | hl
    · exact disjoint_left.1 (hc.disjoint_edge hl hj) (hsubi hy) hy0
    · exact disjoint_left.1 (hc.disjoint_edge hl hi) hy0 (hsubi hy)
  · exact (image_mono hsub).trans e.image_source_eq_target.subset

/-- A disc swap of a stage gives a chain. -/
theorem exists_swap [SigmaCompactSpace N] (hB : SpheresBoundBalls O) (hc : IsStageChain O h g n)
    (hjn : j ≤ n) (hσ : σ = 1 ∨ σ = -1)
    (he : IsMeridianChart (fun x => σ * h j x) e) (hτ : 0 < τ) (hsrc : slab (2 * τ) ⊆ e.source)
    (heO : e.target ⊆ O) (hother : ∀ i ≤ n, i ≠ j → Disjoint e.target {x | h i x = 0}) :
    ∃ s f' R g', IsDiscSwap O (fun x => σ * h j x) e τ s f' R ∧
      IsStageChain O (update h j fun x => σ * f' x) g' n := by
  classical
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hss : ∀ a : ℝ, σ * (σ * a) = a := fun a => by rcases hσ with rfl | rfl <;> ring
  have hzero : {x | σ * h j x = 0} = {x | h j x = 0} := by simp [hσ0]
  have hs := hc.isCompactSide j hjn
  obtain ⟨s, f', R, hS⟩ := exists_isDiscSwap (f := fun x => σ * h j x) hB
    (contMDiff_const.mul hs.contMDiff)
    (fun x => mfderiv_sign_mul_ne_zero hσ hs.regular)
    (hzero.subset.trans fun x hx => hc.subset hjn (show 0 ≤ h j x from Eq.ge hx))
    (fun d hd hdO hdz hdi => by
      rw [hzero] at hdz ⊢
      exact hc.exists_isDiscMap hjn hd hdO hdz hdi)
    (fun x hx c hcc hci hcO => by
      rw [hzero]
      exact hc.not_component_subset_cell hjn ((mul_eq_zero.1 hx).resolve_left hσ0)
        (isCompact_closedBall (0 : E3) 1) (convex_closedBall 0 1) hcc hci hcO)
    he hτ hsrc heO
  have hsub : slab τ ⊆ e.source := fun p hp => hsrc
    ⟨closedBall_subset_closedBall (by linarith) hp.1,
      Icc_subset_Icc (by linarith) (by linarith) hp.2⟩
  have hRi : ∀ i ≤ n, i ≠ j → Disjoint R {x | h i x = 0} := fun i hi hij =>
    hc.disjoint_region hjn hσ0 hS hsub hi hij (hother i hi hij)
  -- a point of the old edge in the region decides the signs of the other stages on it
  have hp0 : ((1 : ℂ), (0 : ℝ)) ∈ e.source :=
    hsrc ⟨mem_closedBall_zero_iff.2 (by simp; linarith), by constructor <;> linarith⟩
  set x₀ := e ((1 : ℂ), (0 : ℝ))
  have hx0R : x₀ ∈ R :=
    (hS.mem_band_iff 1 0 (by simp) (by simp [hτ.le])).2 (by simp [hτ.le])
  have hx0 : h j x₀ = 0 :=
    (mul_eq_zero.1 ((he.eq_zero_iff _ hp0).2 (by simp))).resolve_left hσ0
  have : Nonempty N := ⟨x₀⟩
  have hconst : ∀ i ≤ n, i ≠ j → ∀ x ∈ R, (0 < h i x ↔ 0 < h i x₀) := fun i hi hij x hx => by
    have hne : ∀ y ∈ R, h i y ≠ 0 := fun y hy => disjoint_left.1 (hRi i hi hij) hy
    have hcont := (hc.isCompactSide i hi).contMDiff.continuous.continuousOn (s := R)
    constructor <;> intro hp <;> by_contra hn
    · obtain ⟨w, hw, hw0⟩ :=
        hS.isPreconnected.intermediate_value hx0R hx hcont ⟨not_lt.1 hn, hp.le⟩
      exact hne w hw hw0
    · obtain ⟨w, hw, hw0⟩ :=
        hS.isPreconnected.intermediate_value hx hx0R hcont ⟨not_lt.1 hn, hp.le⟩
      exact hne w hw hw0
  have hbelow : ∀ i < j, R ⊆ {x | 0 < h i x} := fun i hij x hx =>
    (hconst i (hij.le.trans hjn) hij.ne x hx).2 (hc.nested i (hij.trans_le hjn)
      (hc.subset_of_le (Nat.succ_le_of_lt hij) hjn (show 0 ≤ h j x₀ from hx0.ge)))
  have habove : ∀ i, j < i → i ≤ n → ∀ x ∈ R, h i x < 0 := fun i hji hi x hx => by
    refine (not_lt.1 fun hp => ?_).lt_of_ne (disjoint_left.1 (hRi i hi hji.ne') hx)
    have h1 : 0 < h j x₀ := hc.nested j (hji.trans_le hi)
      (hc.subset_of_le (Nat.succ_le_of_lt hji) hi
        (show 0 ≤ h i x₀ from ((hconst i hi hji.ne' x hx).1 hp).le))
    exact h1.ne' hx0
  -- the signs off the region and in it
  have hfiff : ∀ x ∉ R, (0 < σ * f' x ↔ 0 < h j x) ∧ (σ * f' x = 0 ↔ h j x = 0) := fun x hx =>
    hS.sign_iff hσ hx
  set F := {x | h j x = 0}
  set F' := {x | σ * f' x = 0}
  have hFR : R ∩ {x | σ * h j x = 0} = R ∩ F := by rw [hzero]
  have hF'R : R ∩ {x | f' x = 0} = R ∩ F' := by
    ext x
    simp [F', hσ0]
  have hF : F ⊆ {x | 0 ≤ h j x} := fun x hx => Eq.ge hx
  have hf'c : Continuous fun x => σ * f' x := continuous_const.mul hS.contMDiff.continuous
  have hF'sub : F' ⊆ F ∪ R := fun x hx => (em (x ∈ R)).elim .inr fun h => .inl ((hfiff x h).2.1 hx)
  have hF'c : IsCompact F' := (hs.isCompact_zeros.union hS.isCompact).of_isClosed_subset
    (isClosed_eq hf'c continuous_const) hF'sub
  -- the stage before and after
  set S := {x | 0 ≤ h j x}
  set S' := {x | 0 ≤ σ * f' x}
  have hN' : S' ⊆ S ∪ R := fun x hx => (em (x ∈ R)).elim .inr fun h => .inl <| by
    rcases (show 0 ≤ σ * f' x from hx).lt_or_eq with h' | h'
    · exact ((hfiff x h).1.1 h').le
    · exact ((hfiff x h).2.1 h'.symm).ge
  have hN'mem : ∀ x ∈ S, x ∉ R → x ∈ S' := fun x hx hxR => by
    rcases (show 0 ≤ h j x from hx).lt_or_eq with h' | h'
    · exact ((hfiff x hxR).1.2 h').le
    · exact ((hfiff x hxR).2.2 h'.symm).ge
  have hnext : ∀ x, j < n → 0 ≤ h (j + 1) x → 0 < σ * f' x := fun x hjn' hx =>
    (hfiff x fun hR => hx.not_gt (habove (j + 1) (by omega) hjn' x hR)).1.2 (hc.nested j hjn' hx)
  have hprev : ∀ i < j, S' ⊆ {x | 0 < h i x} := fun i hij x hx => (hN' hx).elim
    (fun h => hc.nested i (hij.trans_le hjn) (hc.subset_of_le (Nat.succ_le_of_lt hij) hjn h))
    fun h => hbelow i hij h
  have hcap : IsPreconnected (R ∩ F') ∧ (R ∩ F').Nonempty := by
    rw [← hF'R, hS.cap_eq]
    have hd := isDiscMap_capMap (e := e) hτ hsub
      (show |-s| = 1 by rcases hS.side_eq with h | h <;> simp [h])
    exact ⟨hd.isPreconnected_image, ⟨_, mem_image_of_mem _ (mem_closedBall_self zero_le_one)⟩⟩
  -- the map of the new edge onto the old one
  obtain ⟨A, hA, hAO, hAF, hAR, hAN⟩ : ∃ A, IsClosed A ∧ A ⊆ O ∧ F ⊆ A ∧
      A ∩ R = R ∩ F ∧ (σ = -1 → A = S) := by
    rcases hσ with rfl | rfl
    · exact ⟨F, hs.isCompact_zeros.isClosed, hF.trans (hc.subset hjn), subset_rfl, inter_comm _ _,
        fun h => absurd h (by norm_num)⟩
    · refine ⟨S, hs.isCompact.isClosed, hc.subset hjn, hF, ?_, fun _ => rfl⟩
      refine Subset.antisymm (fun x hx => ⟨hx.2, le_antisymm ?_ hx.1⟩) fun x hx => ⟨hF hx.2, hx.1⟩
      have := hS.nonneg x hx.2
      linarith
  obtain ⟨ρ, hρ, hρb⟩ := hS.exists_deformation A hA hAO (by rw [hFR, hAR])
  rw [hFR, hF'R] at hρb
  have hF'A : F' ⊆ A ∪ R := hF'sub.trans (union_subset_union_left R hAF)
  have hbij : BijOn ρ F' F := by
    have h1 : BijOn ρ (F' \ R) (F \ R) := by
      have : F' \ R = F \ R := Set.ext fun x =>
        ⟨fun hx => ⟨(hfiff x hx.2).2.1 hx.1, hx.2⟩, fun hx => ⟨(hfiff x hx.2).2.2 hx.1, hx.2⟩⟩
      rw [this]
      exact (bijOn_id _).congr fun x hx => (hρ.eqOn (hAF hx.1)).symm
    have h2 := h1.union hρb <| by
      intro a ha b hb hab
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact h1.injOn ha hb hab
      · exact absurd (hab ▸ hρb.mapsTo hb).1 (h1.mapsTo ha).2
      · exact absurd (hab ▸ hρb.mapsTo ha).1 (h1.mapsTo hb).2
      · exact hρb.injOn ha hb hab
    rwa [inter_comm R F', sdiff_union_inter, inter_comm R F, sdiff_union_inter] at h2
  have hρc : ContinuousOn ρ F' := hρ.continuousOn.mono hF'A
  -- the maps to the circle
  set g' : ℕ → N → Circle := if σ = 1 then g else update g j (g j ∘ ρ)
  have hg : ∀ i, i ≠ j → g' i = g i := fun i hij => by
    simp only [g']
    split
    · rfl
    · exact update_of_ne hij _ _
  have hgj : σ = 1 ∧ g' j = g j ∧ S' ⊆ S ∨ σ = -1 ∧ g' j = g j ∘ ρ ∧ S' = S ∪ R := by
    rcases hσ with rfl | rfl
    · refine .inl ⟨rfl, by simp [g'], hN'.trans (union_subset subset_rfl fun x hx => ?_)⟩
      have := hS.nonneg x hx
      rwa [one_mul] at this
    · refine .inr ⟨rfl, ?_, hN'.antisymm (union_subset (fun x hx => ?_) fun x hx => ?_)⟩
      · simp only [g', show ¬(-1 : ℝ) = 1 by norm_num, if_false, update_self]
      · by_cases hxR : x ∈ R
        · show 0 ≤ -1 * f' x
          linarith [hS.nonpos x hxR]
        · exact hN'mem x hx hxR
      · show 0 ≤ -1 * f' x
        linarith [hS.nonpos x hx]
  have hh : ∀ i, i ≠ j → update h j (fun x => σ * f' x) i = h i := fun i hij => update_of_ne hij _ _
  have hhj : update h j (fun x => σ * f' x) j = fun x => σ * f' x := update_self _ _ _
  refine ⟨s, f', R, g', hS, ⟨fun i hi => ?_, fun i hi => ?_, ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩⟩
  · rcases eq_or_ne i j with rfl | hij
    · rw [hhj]
      refine ⟨contMDiff_const.mul hS.contMDiff,
        fun x => mfderiv_sign_mul_ne_zero hσ hS.regular, ?_⟩
      exact (hs.isCompact.union hS.isCompact).of_isClosed_subset
        (isClosed_le continuous_const hf'c) hN'
    · rw [hh i hij]
      exact hc.isCompactSide i hi
  · rcases eq_or_ne i j with rfl | hij
    · rw [hhj]
      show IsConnected S'
      obtain ⟨x, hxR, hx⟩ := hcap.2
      refine ⟨⟨x, show 0 ≤ σ * f' x from Eq.ge hx⟩, ?_⟩
      rcases hgj with ⟨hσ1, -, hsubN⟩ | ⟨-, -, heq⟩
      · subst hσ1
        refine isPreconnected_of_union_of_inter (isClosed_le continuous_const hf'c)
          hS.isCompact.isClosed ?_ ?_
        · have hRN : R ⊆ S := fun y hy => by simpa [S] using hS.nonneg y hy
          rw [show S' ∪ R = S from Subset.antisymm (union_subset hsubN hRN)
            fun y hy => (em (y ∈ R)).elim .inr fun hyR => .inl (hN'mem y hy hyR)]
          exact (hc.isConnected i hjn).isPreconnected
        · rw [show S' ∩ R = R ∩ F' from Set.ext fun y => ⟨fun hy => ⟨hy.2,
            le_antisymm (show (1 : ℝ) * f' y ≤ 0 by simpa using hS.nonpos y hy.2) hy.1⟩,
              fun hy => ⟨Eq.ge hy.2, hy.1⟩⟩]
          exact hcap.1
      · rw [heq]
        exact (hc.isConnected i hjn).isPreconnected.union' ⟨x₀, hx0.ge, hx0R⟩ hS.isPreconnected
    · rw [hh i hij]
      exact hc.isConnected i hi
  · rcases eq_or_ne 0 j with rfl | hij
    · rw [hhj]
      exact hN'.trans (union_subset (hc.subset hjn) hS.subset)
    · rw [hh 0 hij]
      exact hc.zero_subset
  · rcases eq_or_ne i j with rfl | hij
    · rw [hhj, hh (i + 1) (by omega)]
      exact fun x hx => hnext x hi hx
    rw [hh i hij]
    rcases eq_or_ne (i + 1) j with hij' | hij'
    · rw [hij', hhj]
      exact hprev i (by omega)
    · rw [hh _ hij']
      exact hc.nested i hi
  · rcases eq_or_ne i j with rfl | hij
    · rw [hhj]
      intro d hd hdO hdz
      obtain ⟨d₁, hd₁, hd₁O, hd₁e⟩ := hρ.exists_disc hd hdO (hdz.mono_right hF'A)
      obtain ⟨d₂, hd₂, hd₂z, hd₂e⟩ := hc.exists_disc_in_edge i hjn d₁ hd₁ hd₁O fun z hz => by
        rw [hd₁e hz]
        exact hbij.mapsTo (hdz hz)
      refine ⟨invFunOn ρ F' ∘ d₂, (continuousOn_invFunOn hF'c hρc hbij.injOn).comp hd₂
        fun z hz => hbij.surjOn (hd₂z hz), fun z hz => invFunOn_mem (hbij.surjOn (hd₂z hz)),
        fun z hz => ?_⟩
      show invFunOn ρ F' (d₂ z) = d z
      rw [hd₂e hz, hd₁e hz]
      exact hbij.injOn.leftInvOn_invFunOn (hdz hz)
    · rw [hh i hij]
      exact hc.exists_disc_in_edge i hi
  · rcases eq_or_ne i j with rfl | hij
    · rw [hhj]
      intro x hx
      obtain ⟨k⟩ := nonempty_homeomorph_connectedComponentIn hF'c hρc hbij hx
      exact ⟨fun q => (hc.not_sphere i hjn (ρ x) (hbij.mapsTo hx)).false (k.symm.trans q)⟩
    · rw [hh i hij]
      exact hc.not_sphere i hi
  · rcases eq_or_ne i j with rfl | hij
    · rw [hhj]
      rcases hgj with ⟨-, hg1, hsubN⟩ | ⟨hσ1, hg1, heq⟩ <;> rw [hg1]
      · exact (hc.continuousOn i hi).mono hsubN
      · have hAN := hAN hσ1
        subst hAN
        exact (hc.continuousOn i hi).comp (hρ.continuousOn.mono heq.subset)
          (hρ.mapsTo.mono_left heq.subset)
    · rw [hh i hij, hg i hij]
      exact hc.continuousOn i hi
  · rcases eq_or_ne i j with rfl | hij
    · rw [hhj]
      intro d hd hdO hdz
      rcases hgj with ⟨-, hg1, hsubN⟩ | ⟨hσ1, hg1, heq⟩ <;> rw [hg1]
      · exact hc.exists_lift_rim i hi d hd hdO (hdz.mono_right hsubN)
      · have hAN := hAN hσ1
        subst hAN
        obtain ⟨d₁, hd₁, hd₁O, hd₁e⟩ := hρ.exists_disc hd hdO (hdz.mono_right heq.subset)
        obtain ⟨θ, hθ, hθg⟩ := hc.exists_lift_rim i hi d₁ hd₁ hd₁O fun z hz => by
          rw [hd₁e hz]
          exact hρ.mapsTo (heq.subset (hdz hz))
        refine ⟨θ, hθ, fun z hz => ?_⟩
        rw [hθg z hz, hd₁e hz]
        rfl
    · rw [hh i hij, hg i hij]
      exact hc.exists_lift_rim i hi
  · obtain ⟨θ, hθ, hθg⟩ := hc.exists_lift_succ i hi
    rcases eq_or_ne i j with rfl | hij
    · rw [hh (i + 1) (by omega)]
      refine ⟨θ, hθ, fun x hx => ?_⟩
      rcases hgj with ⟨-, hg1, -⟩ | ⟨hσ1, hg1, -⟩ <;> rw [hg1, hθg x hx]
      show g i x = g i (ρ x)
      rw [hρ.eqOn (hAN hσ1 ▸ (show 0 < h i x from hc.nested i hi hx).le)]
      rfl
    rw [hg i hij]
    rcases eq_or_ne (i + 1) j with hij' | hij'
    · rw [hij', hhj]
      rw [hij'] at hθ hθg
      rcases hgj with ⟨-, -, hsubN⟩ | ⟨hσ1, -, heq⟩
      · exact ⟨θ, hθ.mono hsubN, fun x hx => hθg x (hsubN hx)⟩
      obtain ⟨θ', hθ', hθ'g⟩ := exists_circleLift_union (g := g i) hs.isCompact.isClosed
        hS.isCompact.isClosed (P := S) (by
          have hAR' : S ∩ R = R ∩ F := hAN hσ1 ▸ hAR
          rw [hAR', ← hFR]
          exact hS.isPreconnected_disc) ⟨θ, hθ, hθg⟩
        (hS.exists_lift (g i) ((hc.continuousOn i hi).mono fun x hx =>
          (show 0 < h i x from hbelow i (by omega) hx).le))
      exact ⟨θ', hθ'.mono heq.subset, fun x hx => hθ'g x (heq.subset hx)⟩
    · rw [hh _ hij']
      exact ⟨θ, hθ, hθg⟩
  · rcases eq_or_ne i j with rfl | hij
    · rw [hhj]
      rintro ⟨θ, hθ, hθg⟩
      refine hc.not_exists_lift_edge i hi ?_
      rcases hgj with ⟨hσ1, hg1, hsubN⟩ | ⟨-, hg1, -⟩ <;> rw [hg1] at hθg
      · obtain ⟨θ', hθ', hθ'g⟩ := exists_circleLift_union (g := g i) hF'c.isClosed
          hS.isCompact.isClosed (by rw [inter_comm]; exact hcap.1) ⟨θ, hθ, hθg⟩
          (hS.exists_lift (g i) ((hc.continuousOn i hi).mono fun x hx => by
            have := hS.nonneg x hx
            rwa [hσ1, one_mul] at this))
        have hsubF : F ⊆ F' ∪ R := fun x hx =>
          (em (x ∈ R)).elim .inr fun h => .inl ((hfiff x h).2.2 hx)
        exact ⟨θ', hθ'.mono hsubF, fun x hx => hθ'g x (hsubF hx)⟩
      · refine ⟨θ ∘ invFunOn ρ F', hθ.comp ((continuousOn_invFunOn hF'c hρc hbij.injOn).mono
          hbij.image_eq.superset) fun y hy => invFunOn_mem (hbij.surjOn hy), fun y hy => ?_⟩
        rw [comp_apply, hθg _ (invFunOn_mem (hbij.surjOn hy)), comp_apply,
          invFunOn_eq (hbij.surjOn hy)]
    · rw [hh i hij, hg i hij]
      exact hc.not_exists_lift_edge i hi

end IsStageChain

end Canon.Chartwise
