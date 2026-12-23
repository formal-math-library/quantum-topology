import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.InteriorChart

/-!
# Product coordinates near a level disc

Near a compact piece of the zero set of a function `G`, on which a second function `H` is either
an independent coordinate or positive, a retraction onto the zero set and `G` are product
coordinates, and the retraction keeps `H` cut off at a positive height. Near the compact common
zero set of `G` and `H` the two functions and a retraction onto it are product coordinates, which
give a collar of that set in the zero set of `G`.

## Main results

* `exists_levelBand`: the product coordinates near the piece.
* `exists_rimCollar`: the collar of the common zero set.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon

noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- A chart with two given functions as its last two coordinates. -/
structure IsPairChart (G H : M → ℝ) (e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) :
    Prop where
  mem_maximalAtlas : e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M
  coord : ∀ z ∈ e.source, (e z).val 1 = G z ∧ (e z).val 2 = H z

/-- The points with a chart that has the two functions as coordinates. -/
def pairDomain (O : Set M) (G H : M → ℝ) : Set M :=
  {y | ∃ e, IsPairChart G H e ∧ e.source ⊆ O ∧ y ∈ e.source}

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The points with such a chart form an open set. -/
theorem isOpen_pairDomain (O : Set M) (G H : M → ℝ) : IsOpen (pairDomain O G H) :=
  isOpen_iff_forall_mem_open.2 fun _ ⟨e, he, hO, hy⟩ =>
    ⟨e.source, fun _ hz => ⟨e, he, hO, hz⟩, e.open_source, hy⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The level sets of a coordinate cut off at a height are convex. -/
theorem convex_setOf_min_eq (k : Fin 3) (δ a : ℝ) :
    Convex ℝ {b : EuclideanSpace ℝ (Fin 3) | min (b k) δ = a} :=
  (convex_iff_ordConnected.2 (⟨fun x (hx : min x δ = a) y (hy : min y δ = a) _ ht =>
    le_antisymm ((min_le_min_right δ ht.2).trans_eq hy)
      (hx.symm.trans_le (min_le_min_right δ ht.1))⟩ :
    Set.OrdConnected {t : ℝ | min t δ = a})).linear_preimage
      (EuclideanSpace.proj (𝕜 := ℝ) k).toLinearMap

/-- Near a compact piece of the zero set of `G`, on which `H` is an independent coordinate or
positive, the zero set and `G` are product coordinates in which `H`, cut off at a positive height,
depends on the point of the zero set alone. -/
theorem exists_levelBand [T2Space M] [SigmaCompactSpace M] {O : Set M} (hO : IsOpen O)
    (hOi : O ⊆ (𝓡∂ 3).interior M) {G H : M → ℝ}
    (hG : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G O) (hH : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ H O)
    {D : Set M} (hD : IsCompact D) (hDne : D.Nonempty) (hDO : ∀ x ∈ D, x ∈ O ∧ G x = 0)
    (hdG : ∀ x ∈ D, ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x v ≠ (0 : ℝ))
    (hDA : ∀ x ∈ D, x ∈ pairDomain O G H ∨ 0 < H x) :
    ∃ (δ : ℝ) (X : Set M) (Ψ : M → {y : M | y ∈ O ∧ G y = 0} × ℝ), 0 < δ ∧ IsOpen X ∧
      X ⊆ O ∧ D ⊆ X ∧ (∀ y ∈ X, y ∈ pairDomain O G H ∨ δ < H y) ∧
      Topology.IsOpenEmbedding (fun y : X => Ψ y) ∧
      ∀ y ∈ X, (Ψ y).2 = G y ∧ (G y = 0 → ((Ψ y).1 : M) = y) ∧
        min (H (Ψ y).1) δ = min (H y) δ := by
  classical
  set T : Set M := {y | y ∈ O ∧ G y = 0}
  obtain ⟨δ, hδ, hDδ⟩ : ∃ δ > 0, ∀ x ∈ D, x ∈ pairDomain O G H ∨ δ < H x := by
    obtain ⟨b, hb, hle⟩ := (hD.diff (isOpen_pairDomain O G H)).exists_forall_le' (f := H)
      (hH.continuousOn.mono fun x hx => (hDO x hx.1).1) (a := 0)
      fun x hx => (hDA x hx.1).resolve_left hx.2
    exact ⟨b / 2, half_pos hb, fun x hx => (em _).imp_right fun h =>
      lt_of_lt_of_le (half_lt_self hb) (hle x ⟨hx, h⟩)⟩
  set B : Set M := pairDomain O G H ∪ (O ∩ H ⁻¹' Ioi δ)
  have hB₁ : IsOpen (O ∩ H ⁻¹' Ioi δ) := hH.continuousOn.isOpen_inter_preimage hO isOpen_Ioi
  have hB : IsOpen B := (isOpen_pairDomain O G H).union hB₁
  set R : M → M → Prop := fun z w => min (H z) δ = min (H w) δ
  -- charts that flatten the zero set and in which the condition on images is convex
  have hflat : ∀ x ∈ D, ∃ (k : Fin 3) (e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)),
      k ≠ 0 ∧ e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M ∧ x ∈ e.source ∧ e.source ⊆ O ∧
      (∀ z ∈ e.source, (e z).val k = G z) ∧
      ∀ z ∈ e.source, ∃ C : Set (EuclideanSpace ℝ (Fin 3)), Convex ℝ C ∧
        coordProj k (e z).val ∈ C ∧ ∀ w ∈ e.source, R z w ↔ (e w).val ∈ C := by
    intro x hx
    rcases hDδ x hx with ⟨e, he, heO, hxe⟩ | hHx
    · refine ⟨1, e, by decide, he.mem_maximalAtlas, hxe, heO, fun z hz => (he.coord z hz).1,
        fun z hz => ⟨_, convex_setOf_min_eq 2 δ (min (H z) δ), ?_, fun w hw => ?_⟩⟩
      · simp [coordProj_apply, (he.coord z hz).2]
      · show min (H z) δ = min (H w) δ ↔ min ((e w).val 2) δ = min (H z) δ
        rw [(he.coord w hw).2]
        exact eq_comm
    · obtain ⟨v, hv⟩ := hdG x hx
      obtain ⟨e, he, hxe, heU, hcoord⟩ := exists_levelChart hB₁ (hG.mono inter_subset_left)
        ⟨(hDO x hx).1, hHx⟩ ⟨v, fun hb => absurd hb fun hb =>
          disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary (hOi (hDO x hx).1) hb, hv⟩
      refine ⟨2, e, by decide, he, hxe, heU.trans inter_subset_left, hcoord,
        fun z hz => ⟨univ, convex_univ, mem_univ _, fun w hw => iff_of_true ?_ (mem_univ _)⟩⟩
      show min (H z) δ = min (H w) δ
      rw [min_eq_right (le_of_lt (heU hz).2), min_eq_right (le_of_lt (heU hw).2)]
  obtain ⟨r, N, h, hDN⟩ := exists_smooth_retraction_near (T := T) (R := R) hD
    (fun x hx => hDO x hx) fun x hx => by
      obtain ⟨k, e, hk, he, hxe, heO, hcoord, hconv⟩ := hflat x hx
      refine ⟨⟨e, coordProj k, he, fun q => coordProj_eq_self_iff.2 (by simp [coordProj_apply]),
        fun q hq => ?_, fun z hz => ?_, hconv⟩, hxe⟩
      · show 0 ≤ coordProj k q 0
        rw [coordProj_apply, if_neg hk.symm]
        exact hq
      · rw [coordProj_eq_self_iff, hcoord z hz]
        exact and_iff_right (heO hz)
  set U := N ∩ O ∩ B
  have hU : IsOpen U := (h.isOpen.inter hO).inter hB
  have hDU : D ⊆ U := fun x hx => ⟨⟨hDN hx, (hDO x hx).1⟩,
    (hDδ x hx).imp_right fun h => ⟨(hDO x hx).1, h⟩⟩
  obtain ⟨x₀, hx₀⟩ := hDne
  let Ψ : M → T × ℝ := fun y =>
    (if hy : r y ∈ T then ⟨r y, hy⟩ else ⟨x₀, hDO x₀ hx₀⟩, G y)
  have hΨN : ∀ y ∈ N, ((Ψ y).1 : M) = r y := fun y hy => by simp [Ψ, h.mem y hy]
  have hself : ∀ y ∈ N, y ∈ O → G y = 0 → r y = y := fun y hy hyO hy0 =>
    h.eq_self y ⟨hy, hyO, hy0⟩
  obtain ⟨X, hX, hDX, hXe⟩ := exists_isOpenEmbedding_of_isCompact (f := Ψ) hD
    (fun x hx y hy hxy => by
      have := congrArg (fun p => (p.1 : M)) hxy
      simp only [hΨN x (hDN hx), hΨN y (hDN hy)] at this
      rwa [hself x (hDN hx) (hDO x hx).1 (hDO x hx).2,
        hself y (hDN hy) (hDO y hy).1 (hDO y hy).2] at this) fun x hx => by
    obtain ⟨k, e, hk, he, hxe, heO, hcoord, -⟩ := hflat x hx
    set u := EuclideanSpace.single k (1 : ℝ)
    have hu0 : u 0 = 0 := by simp [u, hk.symm]
    obtain ⟨c, -, hxc, hcsub, hre, hc⟩ := h.exists_chart he (coordProj k)
      (fun q => coordProj_eq_self_iff.2 (by simp [coordProj_apply]))
      (fun q hq => show 0 ≤ coordProj k q 0 by rw [coordProj_apply, if_neg hk.symm]; exact hq)
      (fun z hz => by rw [coordProj_eq_self_iff, hcoord z hz]; exact and_iff_right (heO hz))
      u (EuclideanSpace.proj k) (fun q => by simp [coordProj_apply]) (by simp [u]) hU
      (hG.mono fun y hy => hy.1.2) hxe (hDO x hx) (hDN hx) (hDU hx)
      (L := EuclideanSpace.proj k)
      ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivWithinAt.congr (fun q hq => by
          show G (e.symm ((𝓡∂ 3).symm q)) = q k
          rw [← hcoord _ (e.map_target hq.1.1), chart_symm_model_symm hq.2 hq.1.1]) (by
          show G (e.symm ((𝓡∂ 3).symm (e x).val)) = (e x).val k
          rw [symm_model_symm_chart hxe, hcoord x hxe]))
      (fun v hv => coordProj_eq_self_iff.2 hv) fun y hy hry => by
        have h0 : (coordProj k (e (r y)).val + G y • u) 0 = (e (r y)).val 0 := by
          simp [coordProj_apply, hk.symm, hu0]
        rw [h0]
        have h1 := chart_zero_pos_of_interior hry (hOi (h.mem y hy.2).1)
        have h2 := chart_zero_pos_of_interior hy.1.1 (hOi hy.1.2.1.2)
        exact ⟨h1.le, iff_of_false h1.ne' h2.ne'⟩
    refine ⟨c.source, c.open_source, hxc, ?_⟩
    have hemb := isOpenEmbedding_retractionPair (F := ℝ) (T := T) (σ := G) (coordProj k)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight u) (EuclideanSpace.proj k)
      (fun q => by simp [coordProj_apply]) (fun w => by simp [u])
      (fun z hz hzT => coordProj_eq_self_iff.2 ((hcoord z hz).trans (And.right hzT)))
      (fun y hy => hOi (hcsub hy).1.2.1.2) hre (fun y hy => h.mem y (hcsub hy).2)
      (h.smooth.continuousOn.mono fun y hy => (hcsub hy).2)
      (hG.continuousOn.mono fun y hy => (hcsub hy).1.2.1.2) (fun y hy => by simpa using hc y hy)
    convert hemb using 1
    funext y
    exact Prod.ext (Subtype.ext (hΨN _ (hcsub y.2).2)) rfl
  refine ⟨δ, X ∩ U, Ψ, hδ, hX.inter hU, fun y hy => hy.2.1.2, fun x hx => ⟨hDX hx, hDU hx⟩,
    fun y hy => hy.2.2.imp_right And.right, ?_, fun y hy => ⟨rfl, fun h0 => ?_, ?_⟩⟩
  · exact hXe.comp (.of_comp (inclusion (inter_subset_left (s := X) (t := U)))
      hX.isOpenEmbedding_subtypeVal (hX.inter hU).isOpenEmbedding_subtypeVal)
  · rw [hΨN y hy.2.1.1, hself y hy.2.1.1 hy.2.1.2 h0]
  · rw [hΨN y hy.2.1.1]
    exact (h.cond y hy.2.1.1).symm

/-- The compact common zero set of two functions with independent differentials has a collar in
the zero set of the first, along which the second is linear. -/
theorem exists_rimCollar [T2Space M] [SigmaCompactSpace M] {O X : Set M} (hX : IsOpen X)
    (hOi : O ⊆ (𝓡∂ 3).interior M) {G H : M → ℝ} (hXO : X ⊆ O)
    (hG : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G O) (hH : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ H O)
    (hK : IsCompact {y : M | y ∈ O ∧ G y = 0 ∧ H y = 0})
    (hKne : {y : M | y ∈ O ∧ G y = 0 ∧ H y = 0}.Nonempty)
    (hKX : {y : M | y ∈ O ∧ G y = 0 ∧ H y = 0} ⊆ X)
    (hKA : {y : M | y ∈ O ∧ G y = 0 ∧ H y = 0} ⊆ pairDomain O G H) :
    ∃ (ε : ℝ) (γ : {t : {y : M | y ∈ O ∧ G y = 0} | H t = 0} × Ioo (-1 : ℝ) 1 →
        {y : M | y ∈ O ∧ G y = 0}),
      0 < ε ∧ Topology.IsOpenEmbedding γ ∧ (∀ k h, H (γ (k, h)) = ε * h) ∧
      (∀ k, γ (k, ⟨0, by simp⟩) = k.1) ∧ ∀ p, (γ p : M) ∈ X := by
  classical
  set K : Set M := {y | y ∈ O ∧ G y = 0 ∧ H y = 0}
  set T : Set M := {y | y ∈ O ∧ G y = 0}
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (EuclideanSpace.single 0 1)
  let j : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e₁ + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e₂
  let φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).prod (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))
  have hP : ∀ q, P q 0 = q 0 ∧ P q 1 = 0 ∧ P q 2 = 0 := fun q => by simp [P]
  have hj : ∀ w, j w 0 = 0 ∧ j w 1 = w.1 ∧ j w 2 = w.2 := fun w => by simp [j, e₁, e₂]
  have hφP : ∀ q, φ (P q) = 0 := fun q => by simp [φ, (hP q).2.1, (hP q).2.2]
  have hφj : ∀ w, φ (j w) = w := fun w => by simp [φ, (hj w).2.1, (hj w).2.2]
  have hfix : ∀ q : EuclideanSpace ℝ (Fin 3), P q = q ↔ q 1 = 0 ∧ q 2 = 0 := fun q => by
    refine ⟨fun h => h ▸ (hP q).2, fun h => ?_⟩
    ext l
    fin_cases l <;> simp [P, h.1, h.2]
  have hKT : ∀ {e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}, IsPairChart G H e →
      e.source ⊆ O → ∀ z ∈ e.source, z ∈ K ↔ P (e z).val = (e z).val := fun he heO z hz => by
    rw [hfix, (he.coord z hz).1, (he.coord z hz).2]
    exact and_iff_right (heO hz)
  obtain ⟨r, N, h, hKN⟩ :=
      exists_smooth_retraction_near hK (hCT := subset_rfl) (R := fun _ _ => True) fun x hx => by
    obtain ⟨e, he, heO, hxe⟩ := hKA hx
    exact ⟨⟨e, P, he.mem_maximalAtlas, fun q => (hfix _).2 (hP q).2,
      fun q hq => show 0 ≤ P q 0 by rw [(hP q).1]; exact hq,
      hKT he heO,
      fun z hz => ⟨univ, convex_univ, mem_univ _, fun w hw => iff_of_true trivial (mem_univ _)⟩⟩,
      hxe⟩
  set U := N ∩ X
  have hU : IsOpen U := h.isOpen.inter hX
  have hKU : K ⊆ U := fun x hx => ⟨hKN hx, hKX hx⟩
  obtain ⟨x₀, hx₀⟩ := hKne
  let Ψ : M → K × (ℝ × ℝ) := fun y =>
    (if hy : r y ∈ K then ⟨r y, hy⟩ else ⟨x₀, hx₀⟩, (G y, H y))
  have hΨN : ∀ y ∈ N, ((Ψ y).1 : M) = r y := fun y hy => by simp [Ψ, h.mem y hy]
  obtain ⟨Y, hY, hKY, hYe⟩ := exists_isOpenEmbedding_of_isCompact (f := Ψ) hK
    (fun x hx y hy hxy => by
      have := congrArg (fun p => (p.1 : M)) hxy
      simp only [hΨN x (hKN hx), hΨN y (hKN hy)] at this
      rwa [h.eq_self x ⟨hKN hx, hx⟩, h.eq_self y ⟨hKN hy, hy⟩] at this) fun x hx => by
    obtain ⟨e, he, heO, hxe⟩ := hKA hx
    have hτ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun y => G y • e₁ + H y • e₂) U :=
      (((hG.mono fun y hy => hXO hy.2).smul contMDiffOn_const).add
        ((hH.mono fun y hy => hXO hy.2).smul contMDiffOn_const))
    obtain ⟨c, -, hxc, hcsub, hre, hc⟩ := h.exists_chart_complement he.mem_maximalAtlas P
      (fun q => (hfix _).2 (hP q).2) (fun q hq => show 0 ≤ P q 0 by rw [(hP q).1]; exact hq)
      (hKT he heO) (τ := fun y => G y • e₁ + H y • e₂) hU hτ hxe hx (hKN hx) (hKU hx)
      (L := j.comp φ)
      ((j.comp φ).hasFDerivWithinAt.congr (fun q hq => by
          show G (e.symm ((𝓡∂ 3).symm q)) • e₁ + H (e.symm ((𝓡∂ 3).symm q)) • e₂ = j (φ q)
          obtain ⟨h1, h2⟩ := he.coord _ (e.map_target hq.1.1)
          rw [← h1, ← h2, chart_symm_model_symm hq.2 hq.1.1]
          simp [j, φ]) (by
          show G (e.symm ((𝓡∂ 3).symm (e x).val)) • e₁ + H (e.symm ((𝓡∂ 3).symm (e x).val)) • e₂ =
            j (φ (e x).val)
          rw [symm_model_symm_chart hxe, ← (he.coord x hxe).1, ← (he.coord x hxe).2]
          simp [j, φ]))
      (fun a v hav => by
        have h0 : φ v = 0 := by simpa [hφP, hφj] using congrArg φ hav
        simp [h0])
      (fun v hv => (hfix _).2 (by
        have h0 : φ v = 0 := by simpa [hφj] using congrArg φ hv
        simpa [φ, Prod.ext_iff] using h0)) fun y hy hry => by
        have h0 : (P (e (r y)).val + (G y • e₁ + H y • e₂)) 0 = (e (r y)).val 0 := by
          simp [P, e₁, e₂]
        rw [h0]
        have h1 := chart_zero_pos_of_interior hry (hOi (h.mem y hy.2).1)
        have h2 := chart_zero_pos_of_interior hy.1.1 (hOi (hXO hy.1.2.2))
        exact ⟨h1.le, iff_of_false h1.ne' h2.ne'⟩
    refine ⟨c.source, c.open_source, hxc, ?_⟩
    have hemb := isOpenEmbedding_retractionPair (F := ℝ × ℝ) (T := K) (σ := fun y => (G y, H y))
      P j φ hφP hφj (fun z hz hzT => (hKT he heO z hz).1 hzT)
      (fun y hy => hOi (hXO (hcsub hy).1.2.2)) hre (fun y hy => h.mem y (hcsub hy).2)
      (h.smooth.continuousOn.mono fun y hy => (hcsub hy).2)
      ((hG.continuousOn.mono fun y hy => hXO (hcsub hy).1.2.2).prodMk
        (hH.continuousOn.mono fun y hy => hXO (hcsub hy).1.2.2))
      (fun y hy => by simpa [j] using hc y hy)
    convert hemb using 1
    funext y
    exact Prod.ext (Subtype.ext (hΨN _ (hcsub y.2).2)) rfl
  set Z := Y ∩ U
  have hZ : IsOpen Z := hY.inter hU
  have hKZ : K ⊆ Z := fun x hx => ⟨hKY hx, hKU hx⟩
  have hZe : Topology.IsOpenEmbedding fun y : Z => Ψ y :=
    hYe.comp (.of_comp (inclusion (inter_subset_left (s := Y) (t := U)))
      hY.isOpenEmbedding_subtypeVal hZ.isOpenEmbedding_subtypeVal)
  have hΨK : ∀ x : K, Ψ x = (x, (0, 0)) := fun x =>
    Prod.ext (Subtype.ext ((hΨN _ (hKN x.2)).trans (h.eq_self _ ⟨hKN x.2, x.2⟩)))
      (Prod.ext x.2.2.1 x.2.2.2)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := ((0, 0) : ℝ × ℝ))) hZe.isOpen_range
    (by rintro ⟨x, t⟩ ⟨-, rfl : t = _⟩; exact ⟨⟨x, hKZ x.2⟩, hΨK x⟩)
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv _ (hv0 rfl)
  let k' : {t : T | H t = 0} → K := fun k => ⟨k.1.1, k.1.2.1, k.1.2.2, k.2⟩
  have hk' : Continuous k' := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hlift : ∀ p : {t : T | H t = 0} × Ioo (-1 : ℝ) 1,
      (k' p.1, ((0 : ℝ), ε * p.2)) ∈ range fun y : Z => Ψ y := fun p =>
    huv ⟨hu (mem_univ _), hεv (by
      rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero,
        max_eq_right (abs_nonneg _), abs_mul, abs_of_pos hε]
      exact mul_lt_of_lt_one_right hε (abs_lt.2 p.2.2))⟩
  choose d hd using hlift
  have hdGH : ∀ p, G (d p) = 0 ∧ H (d p) = ε * p.2 := fun p =>
    ⟨congrArg (fun q => q.2.1) (hd p), congrArg (fun q => q.2.2) (hd p)⟩
  let γ : {t : T | H t = 0} × Ioo (-1 : ℝ) 1 → T := fun p =>
    ⟨d p, hXO (d p).2.2.2, (hdGH p).1⟩
  have hdc : Continuous d := hZe.isEmbedding.continuous_iff.2 <| by
    rw [show (fun y : Z => Ψ y) ∘ d = _ from funext hd]
    exact (hk'.comp continuous_fst).prodMk (continuous_const.prodMk
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))
  refine ⟨ε, γ, hε, .of_continuous_injective_isOpenMap
    ((continuous_subtype_val.comp hdc).subtype_mk _) (fun p q hpq => ?_) (fun A hA => ?_),
    fun k t => (hdGH _).2, fun k => ?_, fun p => (d p).2.2.2⟩
  · have hdd : d p = d q := Subtype.ext (congrArg (fun z : T => (z : M)) hpq)
    have := (hd p).symm.trans ((congrArg (fun y : Z => Ψ y) hdd).trans (hd q))
    refine Prod.ext (Subtype.ext (Subtype.ext (congrArg (fun z => (z.1 : M)) this)))
      (Subtype.ext ?_)
    exact mul_left_cancel₀ hε.ne' (congrArg (fun z => z.2.2) this)
  · -- the image is cut out of the zero set by the open set over the enlarged domain
    let back : K → {t : T | H t = 0} := fun x => ⟨⟨x.1, x.2.1, x.2.2.1⟩, x.2.2.2⟩
    have hback : Continuous back := (continuous_subtype_val.subtype_mk _).subtype_mk _
    set A' : Set (K × (ℝ × ℝ)) := (fun q => (back q.1, q.2.2 / ε)) ⁻¹'
      (Prod.map id Subtype.val '' A)
    have hA' : IsOpen A' := ((Topology.IsOpenEmbedding.id.prodMap
      isOpen_Ioo.isOpenEmbedding_subtypeVal).isOpenMap _ hA).preimage
        ((hback.comp continuous_fst).prodMk ((continuous_snd.comp continuous_snd).div_const ε))
    have hW : IsOpen (Subtype.val '' ((fun y : Z => Ψ y) ⁻¹' A')) :=
      hZ.isOpenEmbedding_subtypeVal.isOpenMap _ (hA'.preimage hZe.continuous)
    convert hW.preimage (continuous_subtype_val : Continuous (Subtype.val : T → M)) using 1
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨d p, ?_, rfl⟩
      show (back (Ψ (d p).val).1, (Ψ (d p).val).2.2 / ε) ∈ Prod.map id Subtype.val '' A
      rw [show Ψ (d p).val = _ from hd p]
      exact ⟨p, hp, Prod.ext rfl (mul_div_cancel_left₀ _ hε.ne').symm⟩
    · rintro ⟨z, ⟨p, hp, hpz⟩, hzy⟩
      refine ⟨p, hp, Subtype.ext ?_⟩
      show ((d p : Z) : M) = y
      rw [← hzy]
      refine congrArg Subtype.val (hZe.injective ((hd p).trans ?_))
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hpz
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · exact Subtype.ext (congrArg (fun k : {t : T | H t = 0} => (k.1 : M)) h1)
      · show 0 = G z
        exact (hzy ▸ y.2.2).symm
      · show ε * (p.2 : ℝ) = H z
        rw [show ((p.2 : Ioo (-1 : ℝ) 1) : ℝ) = H z / ε from h2, mul_div_cancel₀ _ hε.ne']
  · refine Subtype.ext ?_
    show ((d (k, ⟨0, _⟩) : Z) : M) = (k.1 : M)
    exact congrArg Subtype.val (hZe.injective (a₁ := d (k, ⟨0, by simp⟩))
      (a₂ := ⟨k.1, hKZ (k' k).2⟩) ((hd _).trans (by
        show (k' k, ((0 : ℝ), ε * 0)) = Ψ k.1.1
        rw [mul_zero]; exact (hΨK (k' k)).symm)))

end

end Canon
