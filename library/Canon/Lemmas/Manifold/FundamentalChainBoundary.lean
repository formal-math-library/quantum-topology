/-
The boundary of a locally finite fundamental chain.
-/
import Canon.Lemmas.AlgebraicTopology.LocallyFiniteEmbedding
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.Bordism.Unoriented.TwoFaces
import Canon.Lemmas.BordismPresentation.Signature.Wall.Outward
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.LocallyFiniteFundamental
import Canon.Lemmas.Manifold.ProperCollar
import Canon.Lemmas.Manifold.ProperCollarTwist

/-!
# The boundary of a fundamental chain

Let `N` be the oriented boundary of an oriented manifold `W`, outward normal first; neither needs to
be compact.  The boundary of a locally finite fundamental chain of `W` with multiplicities `m` is a
locally finite fundamental chain of `N`, whose multiplicities are the values of `m` on the boundary.

The proof takes a point `q` of `N` and the segment over `q` in a collar.  A cone with its apex in
the collar has as its base a simplex of `N` which represents the orientation at `q`, and represents
the orientation of `W` at the top of the segment.  A multiple of the cone has the boundary of the
given chain near the segment, and a chain whose boundary misses the segment can be pushed off its
top.

## Main results

* `Manifold.exists_isLocalCycleAt_boundary`: the boundary of a chain near a point of the boundary.
* `Manifold.IsFundamentalChain.exists_push_eq_boundary`: the boundary of a fundamental chain.
-/

open AlgebraicTopology BordismPresentation.SignatureLayer Function Module Set Topology
open scoped ContDiff

noncomputable section

namespace Manifold

section Push

variable {N W : Type} [TopologicalSpace N] [TopologicalSpace W] {k : ℕ}

private theorem succBoundary_push (f : C(N, W)) (z : singularChain N (k + 1)) :
    succBoundary W k (singularChainPush (k + 1) f z) =
      singularChainPush k f (succBoundary N k z) :=
  singularChainBoundary_singularChainPush (k + 1) f z

/-- **A chain whose boundary misses a segment of a collar is trivial at its top**: it can be pushed
off the top along the collar. -/
theorem homologousRel_zero_of_collar {κ : EuclideanHalfSpace 1 × N → W} (hκ : IsOpenEmbedding κ)
    (hcl : ∀ R, IsClosed (κ '' {p | halfLineCoord p.1 ≤ R})) {q : N} {s : ℝ} (hs : 0 ≤ s)
    {c : singularChain W (k + 1)} (hc : succBoundary W k c ∈
      singularChainsIn W (κ '' {p | halfLineCoord p.1 ≤ s ∧ p.2 = q})ᶜ k) :
    HomologousRel {κ (halfLineMk s, q)}ᶜ c 0 := by
  let φ : unitInterval → ℝ → ℝ := fun τ t => max t (τ * (s + 1))
  have hφ : Continuous (uncurry φ) := by
    unfold φ uncurry
    fun_prop
  have hR (τ : unitInterval) (t : ℝ) (ht : s + 1 ≤ t) : φ τ t = t :=
    max_eq_left ((mul_le_of_le_one_left (by linarith) τ.2.2).trans ht)
  let H : C(unitInterval × W, W) :=
    ⟨fun p => collarTwist κ (φ p.1) p.2, continuous_collarTwist_of_isClosed hκ (hcl _) hφ hR⟩
  have hH (τ : unitInterval) (w : W) (h : H (τ, w) = κ (halfLineMk s, q)) :
      ∃ p, κ p = w ∧ φ τ (halfLineCoord p.1) = s ∧ p.2 = q := by
    by_cases hw : w ∈ range κ
    · obtain ⟨p, rfl⟩ := hw
      obtain ⟨h1, h2⟩ :=
        Prod.ext_iff.1 (hκ.injective ((collarTwist_apply hκ.injective _ p).symm.trans h))
      refine ⟨p, rfl, ?_, h2⟩
      rw [← halfLineCoord_map (φ := φ τ) (le_max_of_le_left (halfLineCoord_nonneg p.1))]
      exact (congrArg halfLineCoord h1).trans (halfLineCoord_mk_of_nonneg hs)
    · exact absurd ⟨_, (h.symm.trans (collarTwist_of_notMem_range hw _))⟩ hw
  obtain ⟨r, hr, -, hr'⟩ := exists_singularChainBoundary_prismOperator H (k + 1) c
  have h0 : homotopySlice H 0 = ContinuousMap.id W := ContinuousMap.ext fun w =>
    congrFun ((collarTwist_congr hκ.injective (ψ := id) fun t ht => by
      simp [φ, ht]).trans (collarTwist_id hκ.injective)) w
  refine ⟨prismOperator H (k + 1) c, r - singularChainPush (k + 1) (homotopySlice H 1) c,
    Submodule.sub_mem _ (hr' (κ '' {p | halfLineCoord p.1 ≤ s ∧ p.2 = q})ᶜ _
      (fun w hw τ h => hw ?_) hc)
      (singularChainPush_mem_singularChainsIn_of_forall _ _ (fun w h => ?_) c), ?_⟩
  · obtain ⟨p, rfl, h1, h2⟩ := hH τ w h
    exact ⟨p, ⟨h1 ▸ le_max_left _ _, h2⟩, rfl⟩
  · obtain ⟨p, -, h1, -⟩ := hH 1 w h
    have h2 : s + 1 ≤ s := by
      conv_rhs => rw [← h1]
      simp [φ]
    linarith
  · rw [hr, h0, show singularChainPush _ (ContinuousMap.id W) c = c from Finsupp.mapDomain_id]
    abel

end Push

variable {d : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) N]
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (d + 1 + 1)) W]
  {κ : EuclideanHalfSpace 1 × N → W}

/-- The points of positive height of a collar are interior points. -/
theorem isInteriorPoint_collar
    (hκ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 (d + 1))) (𝓡∂ (d + 1 + 1)) ∞ κ) {s : ℝ} (hs : 0 < s)
    (q : N) : (𝓡∂ (d + 1 + 1)).IsInteriorPoint (κ (halfLineMk s, q)) := by
  refine ((hκ _).isInteriorPoint_iff (by simp)).1
    ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h => ?_)
  rcases (mem_boundary_halfLine_prod_iff _).1 h with h | h
  · exact hs.ne' ((halfLineCoord_mk_of_nonneg hs.le).symm.trans h)
  · exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      BoundarylessManifold.isInteriorPoint h

variable [IsManifold (𝓡 (d + 1)) ∞ N] [IsManifold (𝓡∂ (d + 1 + 1)) ∞ W] [T2Space W]
  {oN : Orientation (𝓡 (d + 1)) N} {oW : Orientation (𝓡∂ (d + 1 + 1)) W} {j : C(N, W)}

/-- **Outward normal first, at a point.**  Let `z` be a chain of `W` whose boundary is the image of
the chain `y` of `N` near the segment over `q` in a collar.  If `z` represents `M` times the
orientation at the top of the segment, then `y` represents `M` times the orientation at `q`. -/
theorem exists_isLocalCycleAt_boundary [T2Space N]
    (hκ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 (d + 1))) (𝓡∂ (d + 1 + 1)) ∞ κ) (hi : Injective κ)
    (hcl : ∀ R, IsClosed (κ '' {p | halfLineCoord p.1 ≤ R}))
    (hrev : (BordismB.halfLine.prod oN).Reverses oW κ) (hj : ∀ x, κ (halfLineMk 0, x) = j x)
    {q : N} {s : ℝ} (hs : 0 < s) {z z₁ : singularChain W (d + 1 + 1)} {y : singularChain N (d + 1)}
    {M : ℤ} (hzy : succBoundary W (d + 1) z - singularChainPush (d + 1) j y ∈
      singularChainsIn W (κ '' {p | halfLineCoord p.1 ≤ s ∧ p.2 = q})ᶜ (d + 1))
    (hz₁ : IsLocalCycleAt oW z₁ (κ (halfLineMk s, q)))
    (hz : HomologousRel {κ (halfLineMk s, q)}ᶜ z (M • z₁)) :
    ∃ y₀, IsLocalCycleAt oN y₀ q ∧ HomologousRel {q}ᶜ y (M • y₀) := by
  have hκo : IsOpenEmbedding κ := hκ.isLocalHomeomorph.isOpenEmbedding_of_injective hi
  let κ' : C(EuclideanHalfSpace 1 × N, W) := ⟨κ, hκo.continuous⟩
  set A : Set W := κ '' {p | halfLineCoord p.1 ≤ s ∧ p.2 = q}
  have hji : Injective j := fun a b h => by
    rw [← hj, ← hj] at h
    exact (Prod.ext_iff.1 (hi h)).2
  have hjA (x : N) : j x ∈ A ↔ x = q := by
    refine ⟨fun ⟨p, ⟨_, hp⟩, h⟩ => ?_, fun h => ⟨(halfLineMk 0, q), ⟨?_, rfl⟩, h ▸ hj q⟩⟩
    · rw [← hj] at h
      rw [← hp, hi h]
    · exact (halfLineCoord_mk_of_nonneg le_rfl).trans_le hs.le
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 := finrank_euclideanSpace_fin
  -- near `q` the chain `y` is a multiple `a` of the orientation
  have hy : succBoundary N d y ∈ singularChainsIn N {q}ᶜ d := by
    have h := succBoundary_mem hzy
    have h1 : succBoundary W d (succBoundary W (d + 1) z) = 0 :=
      singularChainBoundary_singularChainBoundary d z
    rw [map_sub, h1, zero_sub, succBoundary_push, Submodule.neg_mem_iff] at h
    exact singularChainsIn_mono (S := j ⁻¹' Aᶜ) (fun x hx h => hx ((hjA x).2 h)) _
      (mem_singularChainsIn_preimage hji h)
  obtain ⟨y₀, -, hy₀⟩ := exists_forall_isLocalCycleAt oN hn (isCompact_singleton (x := q))
    fun x _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨a, ha⟩ :=
    (hy₀ q rfl).exists_homologousRel_zsmul hn BoundarylessManifold.isInteriorPoint hy
  -- the cone over the orientation
  obtain ⟨τ, σ, c, hτ, hσ, hface, hfaces⟩ := exists_cone oN hn (hy₀ q rfl) hs
  obtain ⟨v, u, hu, hv⟩ := (hτ.zsmul a).trans ha
  have hP := isInteriorPoint_collar hκ hs q
  set C : singularChain W (d + 1 + 1) := singularChainPush (d + 1 + 1) κ' (Finsupp.single σ c)
  have hC : IsLocalCycleAt oW C (κ (halfLineMk s, q)) := by
    refine hσ.push ?_ κ' (((hκ _).isInteriorPoint_iff (by simp)).2 hP) hP
      ((hκ _).mdifferentiableAt (by simp)) (Orientation.preservesAt_neg_left_iff.2 (hrev _))
      fun p hp => hi hp
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, add_comm]
  have hb : succBoundary W (d + 1) C - singularChainPush (d + 1) j (Finsupp.single τ c) ∈
      singularChainsIn W Aᶜ (d + 1) := by
    have h1 : succBoundary (EuclideanHalfSpace 1 × N) (d + 1) (Finsupp.single σ c) = _ :=
      singularChainBoundary_single_succ (d + 1) σ c
    have h2 : singularChainPush (d + 1) j (Finsupp.single τ c) = singularChainPush (d + 1) κ'
        (Finsupp.single ((TopCat.toSSet.obj (TopCat.of (EuclideanHalfSpace 1 × N))).δ 0 σ) c) := by
      rw [singularChainPush_single, singularChainPush_single]
      congr 1
      refine SingularSimplex.ext_toMap fun r => ?_
      rw [toMap_singularSimplexMap, toMap_singularSimplexMap]
      exact (hj _).symm.trans (congrArg κ (hface r).symm)
    rw [succBoundary_push, h1, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, map_add, h2,
      add_sub_cancel_left, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (singularChainPush_mem_singularChainsIn _ κ'
      (S := {p | halfLineCoord p.1 ≤ s ∧ p.2 = q}ᶜ) (T := Aᶜ)
      (fun p hp ⟨p', hp', h⟩ => hp (hi h ▸ hp'))
      (single_mem_singularChainsIn_of_forall_mem _ (hfaces _ (Fin.succ_ne_zero i)) c))
  -- the difference of `z` and `a` times the cone is trivial at the top
  have hE := homologousRel_zero_of_collar hκo hcl hs.le (q := q)
    (c := z - a • C - singularChainPush (d + 1 + 1) j v) (by
      have h1 : succBoundary N (d + 1) v = y - a • Finsupp.single τ c - u := hv
      have h2 := Submodule.add_mem _ (Submodule.sub_mem _ hzy (Submodule.smul_mem _ a hb))
        (singularChainPush_mem_singularChainsIn (d + 1) j (S := {q}ᶜ) (T := Aᶜ)
          (fun x hx h => hx ((hjA x).1 h)) hu)
      convert h2 using 1
      rw [map_sub, map_sub, map_smul, succBoundary_push j, h1, map_sub, map_sub, map_smul]
      module)
  have hjv : HomologousRel {κ (halfLineMk s, q)}ᶜ (singularChainPush (d + 1 + 1) j v) 0 := by
    refine .of_mem (singularChainPush_mem_singularChainsIn_of_forall _ _ (fun x h => ?_) v)
    have h' := (Prod.ext_iff.1 (hi ((hj x).trans h))).1
    exact hs.ne ((halfLineCoord_mk_of_nonneg le_rfl).symm.trans
      ((congrArg halfLineCoord h').trans (halfLineCoord_mk_of_nonneg hs.le)))
  have haM : a = M := by
    by_contra h
    refine hC.zsmul_not_homologousRel_zero finrank_euclideanSpace_fin hP (sub_ne_zero.2 h) ?_
    convert ((hE.add hjv).neg.add hz).add
      ((hC.homologousRel finrank_euclideanSpace_fin hP hz₁).zsmul M).neg using 1 <;> module
  exact ⟨y₀, hy₀ q rfl, haM ▸ ha.symm⟩

/-- **The boundary of a fundamental chain** with multiplicities `m` is a fundamental chain of the
oriented boundary, with the multiplicities that `m` has there. -/
theorem IsFundamentalChain.exists_push_eq_boundary [SigmaCompactSpace W]
    (hj : ContMDiff (𝓡 (d + 1)) (𝓡∂ (d + 1 + 1)) ∞ j) (hbd : oN.IsBoundary j oW)
    (hjp : IsProperMap j) {m : LocallyConstant W ℤ} {c : locallyFiniteChains W (d + 1 + 1)}
    (hc : IsFundamentalChain oW m c) :
    ∃ y : locallyFiniteChains N (d + 1),
      locallyFinitePush (d + 1) hjp y = locallyFiniteBoundary (d + 1) c ∧
        IsFundamentalChain oN (m ∘ j) y := by
  obtain ⟨-, hje, hjr, hjd, -⟩ := id hbd
  have hjc : IsClosedEmbedding j := ⟨hje, hjp.isClosedMap.isClosed_range⟩
  have : T2Space N := hje.t2Space
  obtain ⟨κ, hκ, hi, hκ0, hcl⟩ :=
    exists_collar_of_sigmaCompact finrank_euclideanSpace_fin hj hje hjd hjr
  obtain ⟨y, hy⟩ := exists_locallyFinitePush_eq hjc (hjr ▸ hc.1)
  refine ⟨y, hy, ?_, fun q _ => ?_⟩
  · have h0 : locallyFiniteBoundary d y = 0 := by
      refine locallyFinitePush_injective hjp hjc.injective ?_
      rw [← locallyFiniteBoundary_push, hy, locallyFiniteBoundary_boundary, map_zero]
    rw [h0]
    exact zero_mem _
  · set A : Set W := κ '' {p | halfLineCoord p.1 ≤ 1 ∧ p.2 = q}
    have hκo := hκ.isLocalHomeomorph.isOpenEmbedding_of_injective hi
    have hAc : IsCompact A := ((isCompact_halfLineCoord_le 1).prod
      (isCompact_singleton (x := q))).image hκo.continuous
    have hP : κ (halfLineMk 1, q) ∈ A :=
      ⟨_, ⟨(halfLineCoord_mk_of_nonneg zero_le_one).le, rfl⟩, rfl⟩
    have hjA : j ⁻¹' A ⊆ {q} := fun x ⟨p, ⟨_, hp⟩, h⟩ => by
      rw [← hκ0] at h
      rw [mem_singleton_iff, ← hp, hi h]
    obtain ⟨z₁, hz₁, hz⟩ := hc.2 _ (isInteriorPoint_collar hκ one_pos q)
    obtain ⟨y₀, hy₀, h⟩ := exists_isLocalCycleAt_boundary hκ hi hcl (hbd.reverses_collar hκ hκ0) hκ0
      (q := q) one_pos (z := partOver c hAc) (y := partOver y (isCompact_singleton (x := q)))
      (sub_mem_singularChainsIn_compl fun t ht => by
        rw [← locallyFiniteBoundary_apply_eq (fun s hs => partOver_apply c hAc hs) ht, ← hy]
        exact locallyFinitePush_apply_eq hjp (fun s hs => partOver_apply y _ (hs.mono hjA)) ht)
      hz₁ (hz.homologousRel hP fun s hs => partOver_apply c hAc hs)
    refine ⟨y₀, hy₀, _, fun s hs => partOver_apply y isCompact_singleton hs, ?_⟩
    have hm : m (κ (halfLineMk 1, q)) = m (κ (halfLineMk 0, q)) :=
      (m.isLocallyConstant.comp_continuous (hκo.continuous.comp (Continuous.prodMk_left q))
        ).apply_eq_of_preconnectedSpace _ _
    rw [hκ0] at hm
    rw [hm] at h
    exact h

end Manifold
