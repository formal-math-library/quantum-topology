import Canon.Lemmas.StatementNotions.PLManifold.Descent
import Canon.Lemmas.StatementNotions.PLProducts.Degeneracies

/-!
# Degeneracy maps and regions below functions

Let `π : E → Y` be a map of compact piecewise-linear manifolds, where the dimension of `E` is larger
by one, that is near each of its fibres a degeneracy map of simplices.  If `E` has a
piecewise-linear function that is injective on the fibres, then `π` is the projection of the region
between `0` and a piecewise-linear function on `Y`.

## Main results

* `FurtherNotions.PinchedProducts.exists_region`: the region.
-/

open Set Topology PLBlob PLTopology Function
open scoped Manifold

noncomputable section

namespace FurtherNotions.PinchedProducts

variable {k : ℕ}

/-- The fibres of a map of simplices that is onto on the vertices and doubles one vertex `l`: they
are intervals, and the heights on them are the coordinate of one of the two vertices over `l`. -/
theorem exists_fibreMap {s : Fin (k + 2) → Fin (k + 1)} (hs : Surjective s) :
    ∃ (v : Fin (k + 2)) (X : (Fin (k + 1) → ℝ) × ℝ →ₗ[ℝ] Fin (k + 2) → ℝ),
      (∀ a, (s ⁻¹' {a}).Nontrivial ↔ a = s v) ∧
      (∀ c μ, FunOnFinite.linearMap ℝ ℝ s (X (c, μ)) = c) ∧ (∀ c μ, X (c, μ) v = μ) ∧
      (∀ c ∈ stdSimplex ℝ (Fin (k + 1)), ∀ μ ∈ Icc 0 (c (s v)),
        X (c, μ) ∈ stdSimplex ℝ (Fin (k + 2))) ∧
      ∀ x, X (FunOnFinite.linearMap ℝ ℝ s x, x v) = x ∧
        (0 ≤ x → x v ≤ FunOnFinite.linearMap ℝ ℝ s x (s v)) := by
  classical
  obtain ⟨v, u, huv, hne⟩ : ∃ v u, s v = s u ∧ v ≠ u := by
    by_contra! h
    simpa using Fintype.card_le_of_injective s fun v u huv ↦ h v u huv
  have hsurj : Surjective fun r ↦ s (v.succAbove r) := fun l ↦ by
    obtain ⟨w, rfl⟩ := hs l
    obtain rfl | hw := eq_or_ne w v
    · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne.symm
      exact ⟨r, (congrArg s hr).trans huv.symm⟩
    · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hw
      exact ⟨r, congrArg s hr⟩
  let τ : Fin (k + 1) ≃ Fin (k + 1) :=
    .ofBijective _ ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  have hτ (r) : s (v.succAbove r) = τ r := rfl
  have hD (x : Fin (k + 2) → ℝ) (m) : FunOnFinite.linearMap ℝ ℝ s x m =
      (if s v = m then x v else 0) + x (v.succAbove (τ.symm m)) := by
    refine (FunOnFinite.linearMap_apply_apply ℝ ℝ _ _ _).trans ?_
    rw [Finset.sum_filter, Fin.sum_univ_succAbove _ v]
    simp [hτ, ← Equiv.eq_symm_apply]
  let X : (Fin (k + 1) → ℝ) × ℝ →ₗ[ℝ] Fin (k + 2) → ℝ :=
    .pi (v.insertNth (.snd ℝ _ ℝ) fun r ↦ (LinearMap.proj (τ r)).comp (.fst ℝ _ ℝ) -
      if s v = τ r then .snd ℝ _ ℝ else 0)
  have hXv (c μ) : X (c, μ) v = μ := by simp [X]
  have hXr (c μ r) : X (c, μ) (v.succAbove r) = c (τ r) - if s v = τ r then μ else 0 := by
    simp only [X, LinearMap.pi_apply, Fin.insertNth_apply_succAbove]
    split_ifs <;> simp
  refine ⟨v, X, fun a ↦ ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ?_, ?_⟩, fun c μ ↦ funext fun m ↦ ?_, hXv,
    fun c hc μ hμ ↦ ⟨(Fin.forall_iff_succAbove v).2 ⟨?_, fun r ↦ ?_⟩, ?_⟩,
    fun x ↦ ⟨?_, fun hx ↦ ?_⟩⟩
  · by_contra ha
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq (y := v) (by rintro rfl; exact ha hx.symm : x ≠ v)
    obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq (y := v) (by rintro rfl; exact ha hy.symm : y ≠ v)
    exact hxy (congrArg _ (τ.injective (hx.trans hy.symm)))
  · rintro rfl
    exact ⟨v, rfl, u, huv.symm, hne⟩
  · simp [hD, hXv, hXr]
  · exact hμ.1.trans_eq (hXv c μ).symm
  · rw [hXr]
    split_ifs with h
    · exact sub_nonneg.2 (h ▸ hμ.2)
    · simpa using hc.1 _
  · simp only [Fin.sum_univ_succAbove _ v, hXv, hXr, Finset.sum_sub_distrib, τ.sum_comp c, hc.2]
    simp [← Equiv.symm_apply_eq]
  · refine funext <| (Fin.forall_iff_succAbove v).2 ⟨hXv _ _, fun r ↦ ?_⟩
    simp [hXr, hD]
  · rw [hD, if_pos rfl]
    exact le_add_of_nonneg_right (hx _)

/-- Every neighbourhood of a point of a simplex contains a smaller copy of the simplex. -/
theorem exists_shrink (b : stdSimplex ℝ (Fin (k + 1))) {B : Set (stdSimplex ℝ (Fin (k + 1)))}
    (hB : B ∈ 𝓝 b) : ∃ κ : stdSimplex ℝ (Fin (k + 1)) → stdSimplex ℝ (Fin (k + 1)), IsPL κ ∧
      κ b = b ∧ range κ ⊆ B ∧ range κ ∈ 𝓝 b := by
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1 hB
  obtain ⟨r, hr, hrε, hr1⟩ : ∃ r : ℝ, 0 < r ∧ r < ε ∧ r ≤ 1 :=
    ⟨min (ε / 2) 1, by positivity, (min_le_left _ _).trans_lt (half_lt_self hε), min_le_right _ _⟩
  let a : (Fin (k + 1) → ℝ) →ᵃ[ℝ] Fin (k + 1) → ℝ := AffineMap.homothety b.1 r
  have ha (c : stdSimplex ℝ (Fin (k + 1))) : a c.1 ∈ stdSimplex ℝ (Fin (k + 1)) := by
    have := (convex_stdSimplex ℝ (Fin (k + 1))).lineMap_mem b.2 c.2 ⟨hr.le, hr1⟩
    rwa [← AffineMap.homothety_eq_lineMap] at this
  let κ (c : stdSimplex ℝ (Fin (k + 1))) : stdSimplex ℝ (Fin (k + 1)) := ⟨a c.1, ha c⟩
  refine ⟨κ, isPL_of_affine (Continuous.subtype_mk
    (a.continuous_of_finiteDimensional.comp continuous_subtype_val) _) a fun _ ↦ rfl,
    Subtype.ext (AffineMap.homothety_apply_same _ _), ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩
    refine hεB ((dist_homothety_center b.1 c.1 r).trans_lt ?_)
    rw [Real.norm_of_nonneg hr.le]
    refine (mul_le_of_le_one_right hr.le ((dist_pi_le_iff zero_le_one).2 fun m ↦ ?_)).trans_lt hrε
    exact (abs_sub_le_of_le_of_le (b.2.1 m) (stdSimplex.le_one b m) (c.2.1 m)
      (stdSimplex.le_one c m)).trans_eq (sub_zero 1)
  · let F (z : stdSimplex ℝ (Fin (k + 1))) : Fin (k + 1) → ℝ := b.1 + r⁻¹ • (z.1 - b.1)
    have hF : Continuous F := by fun_prop
    have hpos (m) : ∀ᶠ z in 𝓝 b, 0 ≤ F z m := by
      rcases (b.2.1 m).eq_or_lt with h | h
      · exact .of_forall fun z ↦ by simpa [F, ← h] using mul_nonneg (inv_nonneg.2 hr.le) (z.2.1 m)
      · have h' : 0 < F b m := by simpa [F] using h
        filter_upwards [((continuous_apply m).comp hF).continuousAt.eventually_const_lt h']
          with z hz using hz.le
    filter_upwards [Filter.eventually_all.2 hpos] with z hz
    refine ⟨⟨F z, hz, ?_⟩, Subtype.ext ?_⟩
    · simp [F, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, z.2.2, b.2.2]
    · simp [κ, a, F, AffineMap.homothety_apply, smul_smul, mul_inv_cancel₀ hr.ne']

/-- A continuous injective function takes an interval to the interval between its values at the
ends. -/
theorem image_Icc_eq_uIcc {H : ℝ → ℝ} {l : ℝ} (hl : 0 ≤ l) (hc : ContinuousOn H (Icc 0 l))
    (hinj : InjOn H (Icc 0 l)) : H '' Icc 0 l = uIcc (H 0) (H l) := by
  have h := hc.strictMonoOn_of_injOn_Icc' hl hinj
  rw [← uIcc_of_le hl] at hc h ⊢
  exact h.elim (fun h ↦ hc.image_uIcc_of_monotoneOn h.monotoneOn)
    fun h ↦ hc.image_uIcc_of_antitoneOn h.antitoneOn

/-- The heights on the fibres of a map that is near a fibre a degeneracy map: they form intervals,
whose ends depend piecewise linearly on the fibre. -/
theorem exists_heights {Y : Manifold k} {E : Manifold (k + 1)} {π : E → Y} {g : E → ℝ}
    (hg : PL.IsPLMap 𝓘(ℝ, ℝ) g) (hinj : ∀ y, InjOn g (π ⁻¹' {y}))
    {s : Fin (k + 2) → Fin (k + 1)} (hs : Surjective s) {b : stdSimplex ℝ (Fin (k + 1))}
    {i : stdSimplex ℝ (Fin (k + 1)) → Y} {j : stdSimplex ℝ (Fin (k + 2)) → E} (hi : IsPL i)
    (hj : IsPL j) {B : Set (stdSimplex ℝ (Fin (k + 1)))} (hB : B ∈ 𝓝 b) (hBc : IsClosed B)
    (hiB : InjOn i B) (hBb : i '' B ∈ 𝓝 (i b))
    (hij : ∀ c ∈ B, BijOn j (stdSimplex.map s ⁻¹' {c}) (π ⁻¹' {i c})) :
    ∃ (i' : stdSimplex ℝ (Fin (k + 1)) → Y)
      (q : (stdSimplex ℝ (Fin (k + 1)) ×ˢ Icc (0 : ℝ) 1 : Set _) → E), IsPL i' ∧ IsPL q ∧
      i' b = i b ∧ range i' ∈ 𝓝 (i b) ∧ (∀ z, π (q z) = i' ⟨z.1.1, z.2.1⟩) ∧
      (∀ x, π x ∈ range i' → x ∈ range q) ∧
      (∀ c, g '' (π ⁻¹' {i' c}) =
        uIcc (g (q ⟨(c, 0), c.2, by simp⟩)) (g (q ⟨(c, 1), c.2, by simp⟩))) ∧
      (g (q ⟨(b, 0), b.2, by simp⟩) = g (q ⟨(b, 1), b.2, by simp⟩) ↔
        ∃ a, (s ⁻¹' {a}).Nontrivial ∧ b.1 a = 0) := by
  obtain ⟨w, X, hXs, hXD, hXw, hXΔ, hX⟩ := exists_fibreMap hs
  obtain ⟨κ, hκ, hκb, hκB, hκn⟩ := exists_shrink b hB
  obtain ⟨K, hK⟩ := exists_extension κ
  have hKΔ := isPLOn_of_isCompact (isCompact_stdSimplex ℝ _) ((isPL_iff_isPLOn hK).1 hκ)
  let Q (z : (Fin (k + 1) → ℝ) × ℝ) : Fin (k + 2) → ℝ := X (K z.1, min z.2 (K z.1 (s w)))
  have hQ : IsPLOn Q (stdSimplex ℝ (Fin (k + 1)) ×ˢ Icc (0 : ℝ) 1) := by
    let R : Set ((Fin (k + 1) → ℝ) × ℝ) := stdSimplex ℝ (Fin (k + 1)) ×ˢ Icc (0 : ℝ) 1
    have h : IsPLOn (fun z ↦ K z.1) R := hKΔ.comp (isPLOn_affine AffineMap.fst R) fun _ hz ↦ hz.1
    exact (isPLOn_affine X.toAffineMap univ).comp (h.prodMk ((isPLOn_affine AffineMap.snd R).min
      ((isPLOn_apply (s w) univ).comp h (mapsTo_univ _ _)))) (mapsTo_univ _ _)
  have hQΔ (z : (stdSimplex ℝ (Fin (k + 1)) ×ˢ Icc (0 : ℝ) 1 : Set _)) :
      Q z.1 ∈ stdSimplex ℝ (Fin (k + 2)) := by
    have h := hK ⟨z.1.1, z.2.1⟩
    have hmem : K z.1.1 ∈ stdSimplex ℝ (Fin (k + 1)) := h ▸ (κ _).2
    exact hXΔ _ hmem _ ⟨le_min z.2.2.1 (hmem.1 _), min_le_right _ _⟩
  have hmap (c : stdSimplex ℝ (Fin (k + 1))) {μ} (hμ : μ ∈ Icc 0 ((κ c).1 (s w))) :
      stdSimplex.map s ⟨X ((κ c).1, μ), hXΔ _ (κ c).2 _ hμ⟩ = κ c := Subtype.ext (hXD _ _)
  have hQc (c : stdSimplex ℝ (Fin (k + 1))) (t : ℝ) :
      Q (c.1, t) = X ((κ c).1, min t ((κ c).1 (s w))) := by simp only [Q, hK]
  obtain ⟨G, hG⟩ := exists_extension fun x ↦ (⟨g (j x), trivial⟩ : (univ : Set ℝ))
  have hGc : ContinuousOn G (stdSimplex ℝ (Fin (k + 2))) :=
    continuousOn_iff_continuous_domRestrict.2
      ((hg.1.comp hj.continuous).congr fun x ↦ (hG x).symm)
  have hfib {c x} (hx : stdSimplex.map s x = κ c) :
      x.1 w ∈ Icc 0 ((κ c).1 (s w)) ∧ X ((κ c).1, x.1 w) = x.1 := by
    have h : FunOnFinite.linearMap ℝ ℝ s x.1 = (κ c).1 := congrArg Subtype.val hx
    exact ⟨⟨x.2.1 w, h ▸ (hX x.1).2 x.2.1⟩, h ▸ (hX x.1).1⟩
  have hj' (c) := hij (κ c) (hκB ⟨c, rfl⟩)
  let H (c : stdSimplex ℝ (Fin (k + 1))) (μ : ℝ) : ℝ := G (X ((κ c).1, μ))
  have hHj (c) {μ} (hμ : μ ∈ Icc 0 ((κ c).1 (s w))) :
      H c μ = g (j ⟨X ((κ c).1, μ), hXΔ _ (κ c).2 _ hμ⟩) := hG ⟨_, hXΔ _ (κ c).2 _ hμ⟩
  have hHi (c) : InjOn (H c) (Icc 0 ((κ c).1 (s w))) := fun μ hμ ν hν h ↦ by
    rw [hHj c hμ, hHj c hν] at h
    have h1 := (hj' c).injOn (hmap c hμ) (hmap c hν)
      (hinj _ ((hj' c).mapsTo (hmap c hμ)) ((hj' c).mapsTo (hmap c hν)) h)
    exact (hXw _ _).symm.trans ((congrFun (congrArg Subtype.val h1) w).trans (hXw _ _))
  have hHg (c) : H c '' Icc 0 ((κ c).1 (s w)) = g '' (π ⁻¹' {i (κ c)}) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨μ, hμ, rfl⟩
      exact ⟨_, (hj' c).mapsTo (hmap c hμ), (hHj c hμ).symm⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (hj' c).surjOn hz
      obtain ⟨hμ, h⟩ := hfib hx
      refine ⟨_, hμ, (hHj c hμ).trans ?_⟩
      exact congrArg (fun x ↦ g (j x)) (Subtype.ext h)
  have hHc (c) : ContinuousOn (H c) (Icc 0 ((κ c).1 (s w))) :=
    hGc.comp (X.continuous_of_finiteDimensional.comp (by fun_prop)).continuousOn
      fun μ hμ ↦ hXΔ _ (κ c).2 _ hμ
  have hμ (c) {t : ℝ} (ht : 0 ≤ t) : min t ((κ c).1 (s w)) ∈ Icc 0 ((κ c).1 (s w)) :=
    ⟨le_min ht ((κ c).2.1 _), min_le_right _ _⟩
  have hq (c : stdSimplex ℝ (Fin (k + 1))) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (⟨Q (c.1, t), hQΔ ⟨(c.1, t), c.2, ht⟩⟩ : stdSimplex ℝ (Fin (k + 2))) =
        ⟨X ((κ c).1, min t ((κ c).1 (s w))), hXΔ _ (κ c).2 _ (hμ c ht.1)⟩ :=
    Subtype.ext (hQc c t)
  have h0 (c) : g (j ⟨Q (c.1, 0), hQΔ ⟨(c.1, 0), c.2, by simp⟩⟩) = H c 0 := by
    refine (congrArg (fun x ↦ g (j x)) (hq c 0 (by simp))).trans
      ((hHj c (hμ c le_rfl)).symm.trans ?_)
    rw [min_eq_left ((κ c).2.1 _)]
  have h1 (c) : g (j ⟨Q (c.1, 1), hQΔ ⟨(c.1, 1), c.2, by simp⟩⟩) = H c ((κ c).1 (s w)) := by
    refine (congrArg (fun x ↦ g (j x)) (hq c 1 (by simp))).trans
      ((hHj c (hμ c zero_le_one)).symm.trans (congrArg _ (min_eq_right ?_)))
    exact stdSimplex.le_one (κ c) (s w)
  refine ⟨i ∘ κ, fun z ↦ j ⟨Q z.1, hQΔ z⟩, hi.comp hκ, hj.comp ((isPL_iff_isPLOn (f' := Q)
    fun _ ↦ rfl).2 fun _ _ ↦ ⟨_, self_mem_nhdsWithin, hQ⟩), congrArg i hκb, ?_, fun z ↦ ?_,
    fun x hx ↦ ?_, fun c ↦ ?_, ?_⟩
  · have : CompactSpace B := isCompact_iff_compactSpace.1 hBc.isCompact
    have hf := ((hi.continuous.comp continuous_subtype_val).isClosedEmbedding
      (injOn_iff_injective.1 hiB)).isEmbedding.map_nhds_of_mem ⟨b, mem_of_mem_nhds hB⟩
      (by rwa [range_comp, Subtype.range_coe])
    refine Filter.mem_of_superset (hf ▸ Filter.image_mem_map
      (continuous_subtype_val.continuousAt.preimage_mem_nhds hκn)) ?_
    rintro _ ⟨_, ⟨c, hc⟩, rfl⟩
    exact ⟨c, congrArg i hc⟩
  · exact (congrArg (fun x ↦ π (j x)) (hq ⟨z.1.1, z.2.1⟩ z.1.2 z.2.2)).trans
      ((hj' _).mapsTo (hmap _ (hμ _ z.2.2.1)))
  · obtain ⟨c, hc⟩ := hx
    obtain ⟨x', hx', rfl⟩ := (hj' c).surjOn hc.symm
    obtain ⟨h1, h2⟩ := hfib hx'
    refine ⟨⟨(c.1, x'.1 w), c.2, x'.2.1 w, stdSimplex.le_one x' w⟩, ?_⟩
    refine congrArg j (Subtype.ext ((hQc c _).trans ?_))
    rw [min_eq_left h1.2, h2]
  · exact (hHg c).symm.trans ((image_Icc_eq_uIcc ((κ c).2.1 _) (hHc c) (hHi c)).trans
      (congrArg₂ _ (h0 c).symm (h1 c).symm))
  · refine (Eq.congr (h0 b) (h1 b)).trans ?_
    rw [(hHi b).eq_iff ⟨le_rfl, (κ b).2.1 _⟩ ⟨(κ b).2.1 _, le_rfl⟩, hκb]
    simp only [hXs, exists_eq_left, eq_comm]

/-- A piecewise-linear function of two piecewise-linear functions is piecewise linear. -/
theorem isPLMap_comp₂ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {R : Set V}
    {u v : R → ℝ} (hu : PL.IsPLMap 𝓘(ℝ, ℝ) u) (hv : PL.IsPLMap 𝓘(ℝ, ℝ) v) {F : ℝ × ℝ → ℝ}
    (hF : IsPLOn F univ) : PL.IsPLMap 𝓘(ℝ, ℝ) fun x ↦ F (u x, v x) := by
  have h : IsPL fun z : ((univ : Set ℝ) ×ˢ (univ : Set ℝ) : Set _) ↦ (⟨F z.1, trivial⟩ : univ) :=
    (isPL_iff_isPLOn (f' := F) fun _ ↦ rfl).2 fun _ _ ↦
      ⟨_, self_mem_nhdsWithin, hF.mono (subset_univ _)⟩
  exact h.comp (IsPL.prodMk (Q := univ) (R := univ) (f := fun x ↦ ⟨u x, trivial⟩)
    (g := fun x ↦ ⟨v x, trivial⟩) hu hv)

/-- A map onto a manifold with a function that is injective on the fibres is **the projection of a
region**, if near every fibre it is a degeneracy map of simplices. -/
theorem exists_region {Y : Manifold k} {E : Manifold (k + 1)} {P : Set Y} {π : E → Y}
    (hπ : ∀ y, ∃ (s : Fin (k + 2) → Fin (k + 1)) (b : stdSimplex ℝ (Fin (k + 1))), Surjective s ∧
      (∃ (i : stdSimplex ℝ (Fin (k + 1)) → Y) (j : stdSimplex ℝ (Fin (k + 2)) → E),
        IsPL i ∧ IsPL j ∧ i b = y ∧ ∃ B ∈ 𝓝 b, IsClosed B ∧ InjOn i B ∧ i '' B ∈ 𝓝 y ∧
          ∀ c ∈ B, BijOn j (stdSimplex.map s ⁻¹' {c}) (π ⁻¹' {i c})) ∧
      (y ∈ P ↔ ∃ a, (s ⁻¹' {a}).Nontrivial ∧ b.1 a = 0))
    {g : E → ℝ} (hg : PL.IsPLMap 𝓘(ℝ, ℝ) g) (hinj : ∀ y, InjOn g (π ⁻¹' {y})) :
    ∃ φ : Y → ℝ, PL.IsPLMap 𝓘(ℝ, ℝ) φ ∧ (∀ y, 0 ≤ φ y ∧ (φ y = 0 ↔ y ∈ P)) ∧
      ∃ e : PLHomeo E.carrier (regionBelow φ), ∀ x, (e x).1.1 = π x := by
  have hloc (y : Y) : ∃ (i : stdSimplex ℝ (Fin (k + 1)) → Y)
      (q : (stdSimplex ℝ (Fin (k + 1)) ×ˢ Icc (0 : ℝ) 1 : Set _) → E), IsPL i ∧ IsPL q ∧
      range i ∈ 𝓝 y ∧ (∀ z, π (q z) = i ⟨z.1.1, z.2.1⟩) ∧ (∀ x, π x ∈ range i → x ∈ range q) ∧
      ∃ u v : stdSimplex ℝ (Fin (k + 1)) → ℝ, PL.IsPLMap 𝓘(ℝ, ℝ) u ∧ PL.IsPLMap 𝓘(ℝ, ℝ) v ∧
        (∀ c, g '' (π ⁻¹' {i c}) = uIcc (u c) (v c)) ∧ ∃ c, i c = y ∧ (u c = v c ↔ y ∈ P) := by
    obtain ⟨s, b, hs, ⟨i, j, hi, hj, rfl, B, hB, hBc, hiB, hBb, hij⟩, hP⟩ := hπ y
    obtain ⟨i', q, hi', hq, hb, hn, hπq, hqE, hgq, hbP⟩ :=
      exists_heights hg hinj hs hi hj hB hBc hiB hBb hij
    have hend (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : PL.IsPLMap 𝓘(ℝ, ℝ)
        fun c : stdSimplex ℝ (Fin (k + 1)) ↦ g (q ⟨(c, t), c.2, ht⟩) :=
      IsPL.comp (g := fun x ↦ (⟨g x, trivial⟩ : (univ : Set ℝ))) hg (hq.comp (isPL_of_affine
        (by fun_prop) ((AffineMap.id ℝ _).prod (.const ℝ _ t)) fun _ ↦ rfl))
    exact ⟨i', q, hi', hq, hn, hπq, hqE, _, _, hend 0 (by simp), hend 1 (by simp), hgq, b, hb,
      hbP.trans hP.symm⟩
  choose i q hi hq hiy hπq hqE u v hu hv huv hP using hloc
  have : CompactSpace Y := isCompact_iff_compactSpace.1 Y.isCompact
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun y ↦ range (i y)) fun y _ ↦ hiy y
  have hcov (y : Y) : ∃ (a : t) (c : _), i a c = y := by
    obtain ⟨a, ha, c, hc⟩ := mem_iUnion₂.1 (ht.2 (mem_univ y))
    exact ⟨⟨a, ha⟩, c, hc⟩
  obtain ⟨C, hC, hne, hK, p, hp, hps⟩ := exists_isPL_onto_stdSimplex k
  have hY {h : Y → ℝ} (hh : ∀ y, PL.IsPLMap 𝓘(ℝ, ℝ) (h ∘ i y)) : PL.IsPLMap 𝓘(ℝ, ℝ) h := by
    refine isPL_of_forall_comp (ι := t) (fun _ ↦ hC) (fun _ ↦ hne) (fun _ ↦ hK)
      (fun a ↦ (hi a).comp hp) (fun y ↦ ?_) (h := fun y ↦ (⟨h y, trivial⟩ : (univ : Set ℝ)))
      fun a ↦ IsPL.comp (g := fun c ↦ (⟨h (i a c), trivial⟩ : (univ : Set ℝ))) (hh a) hp
    obtain ⟨a, c, rfl⟩ := hcov y
    obtain ⟨x, rfl⟩ := hps c
    exact ⟨a, x, rfl⟩
  have hπ : IsPL π := by
    refine isPL_of_forall_comp (ι := t) (C := fun _ ↦ C ×ˢ Icc (0 : ℝ) 1)
      (fun _ ↦ hC.prod (convex_Icc 0 1)) (fun _ ↦ ?_) (fun _ ↦ hK.prod isCompact_Icc)
      (fun a ↦ (hq a).comp ((hp.comp isPL_prod_fst).prodMk isPL_prod_snd)) (fun x ↦ ?_)
      fun a ↦ ?_
    · rw [interior_prod_eq, interior_Icc]
      exact hne.prod (nonempty_Ioo.2 one_pos)
    · obtain ⟨a, ha⟩ := hcov (π x)
      obtain ⟨⟨⟨c, t⟩, hc, ht⟩, rfl⟩ := hqE a x ha
      obtain ⟨x, hx⟩ := hps ⟨c, hc⟩
      exact ⟨a, ⟨(x, t), x.2, ht⟩,
        congrArg (q a) (Subtype.ext (Prod.ext (by exact congrArg Subtype.val hx) rfl))⟩
    · convert (hi a).comp (hp.comp isPL_prod_fst)
      exact funext fun z ↦ hπq a _
  let m (y : Y) : ℝ := sInf (g '' (π ⁻¹' {y}))
  let M (y : Y) : ℝ := sSup (g '' (π ⁻¹' {y}))
  have hm (y c) : m (i y c) = min (u y c) (v y c) :=
    (congrArg sInf (huv y c)).trans (csInf_Icc min_le_max)
  have hM (y c) : M (i y c) = max (u y c) (v y c) :=
    (congrArg sSup (huv y c)).trans (csSup_Icc min_le_max)
  have hmM (y) : g '' (π ⁻¹' {y}) = Icc (m y) (M y) := by
    obtain ⟨a, c, rfl⟩ := hcov y
    rw [hm, hM, huv, uIcc]
  have h1 := isPLOn_affine (AffineMap.fst (k := ℝ) (P1 := ℝ) (P2 := ℝ)) univ
  have h2 := isPLOn_affine (AffineMap.snd (k := ℝ) (P1 := ℝ) (P2 := ℝ)) univ
  have hmPL : PL.IsPLMap 𝓘(ℝ, ℝ) m := hY fun y ↦
    (funext (hm y) : m ∘ i y = _) ▸ isPLMap_comp₂ (hu y) (hv y) (h1.min h2)
  have hMPL : PL.IsPLMap 𝓘(ℝ, ℝ) M := hY fun y ↦
    (funext (hM y) : M ∘ i y = _) ▸ isPLMap_comp₂ (hu y) (hv y) (h1.max h2)
  let F (x : E) : (Y.carrier ×ˢ univ : Set ((Fin Y.ambientDim → ℝ) × ℝ)) :=
    ⟨((π x).1, g x - m (π x)), (π x).2, trivial⟩
  have hF : IsPL F := hπ.prodMk (R := univ) (g := fun x ↦ ⟨g x - m (π x), trivial⟩)
    (isPLMap_comp₂ hg (IsPL.comp (g := fun y ↦ (⟨m y, trivial⟩ : (univ : Set ℝ))) hmPL hπ)
      (h1.sub h2))
  obtain ⟨e, he⟩ := exists_plHomeo_range hF fun x x' h ↦ by
    have h := congrArg Subtype.val h
    have h' : π x = π x' := Subtype.ext (congrArg Prod.fst h)
    refine hinj _ h' rfl (sub_left_injective (b := m (π x')) ?_)
    simpa only [F, h'] using congrArg Prod.snd h
  refine ⟨fun y ↦ M y - m y, isPLMap_comp₂ hMPL hmPL (h1.sub h2), fun y ↦ ?_, e.trans (.ofEq ?_),
    fun x ↦ congrArg Prod.fst (he x)⟩
  · obtain ⟨c, hc, h⟩ := hP y
    have h3 := hm y c
    have h4 := hM y c
    rw [hc] at h3 h4
    rw [← h, sub_nonneg, sub_eq_zero, h3, h4]
    exact ⟨min_le_max, sup_eq_inf⟩
  · ext ⟨y, t⟩
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, h⟩
      have hx : g x ∈ Icc (m (π x)) (M (π x)) := hmM _ ▸ ⟨x, rfl, rfl⟩
      exact h ▸ ⟨(π x).2, sub_nonneg.2 hx.1, sub_le_sub_right hx.2 _⟩
    · rintro ⟨hy, ht⟩
      obtain ⟨x, hx, hxt⟩ : t + m ⟨y, hy⟩ ∈ g '' (π ⁻¹' {⟨y, hy⟩}) :=
        hmM _ ▸ ⟨le_add_of_nonneg_left ht.1, le_sub_iff_add_le.1 ht.2⟩
      have hx : π x = ⟨y, hy⟩ := hx
      exact ⟨_, ⟨x, rfl⟩, Prod.ext (congrArg Subtype.val hx)
        (by simp only [F, hx, hxt, add_sub_cancel_right])⟩

end FurtherNotions.PinchedProducts
